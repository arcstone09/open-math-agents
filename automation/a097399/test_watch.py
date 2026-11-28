import copy
from datetime import datetime, timedelta, timezone
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('watch', Path(__file__).with_name('watch.py'))
w = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w)
NOW = datetime(2026, 11, 28, 18, tzinfo=timezone.utc)
STATEMENT = b'the exact registered statement'
PROOF = b'import OMAStatements.S_oeis_a097399\nproof body'
CFG = {'expires_at': (NOW + timedelta(days=7)).isoformat(),
       'statement_sha256': w.digest(STATEMENT), 'formal_conjectures_commit': 'pinned',
       'record_url': 'https://github.com/arcstone09/open-math-agents/commit/example',
       'proof_sha256': w.digest(PROOF)}

class Fake:
    def __init__(self):
        self.calls = []
        self.pr = {'state': 'open', 'merged': True}
        self.existing = []
        self.branch = None
        self.statement = STATEMENT
        self.proof = None
        self.catalog = {'meta': {'upstreamCommit': 'pinned'}, 'problems': []}
        self.comparison = [{'filename': w.PROOF_PATH, 'status': 'added'}]

    def request(self, method, path, data=None, missing_ok=False):
        self.calls.append((method, path, data))
        if method == 'GET':
            if path.endswith('/pulls/36751'): return self.pr
            if '/pulls?' in path: return self.existing
            if path.endswith('/git/ref/heads/main'): return {'object': {'sha': 'base'}}
            if '/git/commits/base' in path: return {'tree': {'sha': 'base-tree'}}
            if path.endswith('/git/ref/heads/' + w.PROOF_BRANCH): return self.branch
            if '/compare/' in path: return {'files': self.comparison}
        if method == 'POST':
            if path.endswith('/git/trees'): return {'sha': 'new-tree'}
            if path.endswith('/git/commits'): return {'sha': 'new-head'}
            if path.endswith('/git/refs'): return {'ref': data['ref']}
            if path.endswith('/pulls'): return {'html_url': 'https://github.com/example/pull/123'}
        if method in ('PUT', 'DELETE'): return None
        raise AssertionError((method, path))

    def file(self, repo, path, ref):
        if path == w.STATEMENT_PATH: return self.statement
        if path == w.PROOF_PATH: return self.proof
        if path == 'data/catalog.json': return json.dumps(self.catalog).encode()
        raise AssertionError(path)

class Tests(unittest.TestCase):
    def test_unmerged_waits_without_writing(self):
        api = Fake(); api.pr['merged'] = False
        self.assertEqual(w.inspect(api, CFG, NOW)['state'], 'waiting')
        self.assertTrue(all(c[0] == 'GET' for c in api.calls))

    def test_closed_statement_stops(self):
        api = Fake(); api.pr = {'state': 'closed', 'merged': False}
        self.assertEqual(w.inspect(api, CFG, NOW)['state'], 'closed')

    def test_changed_statement_refuses_submission(self):
        api = Fake(); api.statement = STATEMENT + b'changed'
        with self.assertRaisesRegex(w.Stop, 'Merged statement differs'):
            w.inspect(api, CFG, NOW)
        self.assertTrue(all(c[0] == 'GET' for c in api.calls))

    def test_changed_toolchain_refuses_submission(self):
        api = Fake(); api.catalog['meta']['upstreamCommit'] = 'changed'
        with self.assertRaisesRegex(w.Stop, 'pinned Lean/Mathlib'):
            w.inspect(api, CFG, NOW)

    def test_changed_target_refuses_submission(self):
        api = Fake(); api.catalog['problems'] = [{'id': 'oeis-a097399', 'decl': 'wrong'}]
        with self.assertRaisesRegex(w.Stop, 'registered target changed'):
            w.inspect(api, CFG, NOW)

    def test_other_accepted_proof_stops(self):
        api = Fake(); api.proof = b'already on upstream'
        self.assertEqual(w.inspect(api, CFG, NOW)['state'], 'already-proved')

    def test_existing_pr_is_not_duplicated(self):
        api = Fake(); api.existing = [{'html_url': 'existing'}]
        self.assertEqual(w.inspect(api, CFG, NOW), {'state': 'submitted', 'message': 'existing'})
        self.assertTrue(all(c[0] == 'GET' for c in api.calls))

    def test_deadline_stops_without_network(self):
        api = Fake()
        self.assertEqual(w.inspect(api, CFG, NOW + timedelta(days=8))['state'], 'expired')
        self.assertEqual(api.calls, [])

    def test_ready_creates_only_one_proof_pr(self):
        api = Fake(); ready = w.inspect(api, CFG, NOW)
        result = w.submit(api, CFG, PROOF, ready)
        self.assertTrue(result.endswith('/123'))
        writes = [c for c in api.calls if c[0] != 'GET']
        self.assertEqual(len(writes), 4)
        tree = writes[0][2]
        self.assertEqual(tree['base_tree'], 'base-tree')
        self.assertEqual([e['path'] for e in tree['tree']], [w.PROOF_PATH])
        self.assertEqual(writes[1][2]['parents'], ['base'])
        self.assertEqual(writes[2][2]['ref'], 'refs/heads/' + w.PROOF_BRANCH)
        self.assertEqual(writes[3][2]['base'], 'main')
        self.assertNotIn('/merge', writes[3][1])

    def test_conflicting_branch_is_not_overwritten(self):
        api = Fake(); api.branch = {'object': {'sha': 'existing'}}; api.proof = b'not ours'
        with self.assertRaisesRegex(w.Stop, 'refusing to overwrite'):
            w.submit(api, CFG, PROOF, {'base': 'base', 'tree': 'base-tree'})
        self.assertTrue(all(c[0] == 'GET' for c in api.calls))

    def test_wrong_diff_never_creates_pr(self):
        api = Fake(); api.comparison.append({'filename': 'unrelated', 'status': 'modified'})
        with self.assertRaisesRegex(w.Stop, 'more than the one'):
            w.submit(api, CFG, PROOF, {'base': 'base', 'tree': 'base-tree'})
        self.assertFalse(any(c[0] == 'POST' and c[1].endswith('/pulls') for c in api.calls))

    def test_retry_after_lost_pr_response_is_idempotent(self):
        api = Fake(); api.branch = {'object': {'sha': 'existing'}}; api.proof = PROOF
        api.existing = [{'html_url': 'existing'}]
        self.assertEqual(w.submit(api, CFG, PROOF, {'base': 'base', 'tree': 'base-tree'}), 'existing')
        self.assertTrue(all(c[0] == 'GET' for c in api.calls))

    def test_dry_run_cannot_write(self):
        api = w.GitHub('not-a-real-token', dry_run=True)
        with self.assertRaisesRegex(w.Stop, 'Dry run attempted a write'):
            api.request('POST', '/repos/' + w.UPSTREAM + '/pulls', {})

    def test_only_expected_github_destinations(self):
        api = w.GitHub('not-a-real-token')
        with self.assertRaisesRegex(w.Stop, 'unexpected API destination'):
            api.request('GET', '/repos/another/repo/issues')

    def test_cleanup_is_task_scoped(self):
        api = Fake(); w.finish(api)
        self.assertEqual([(c[0], c[1]) for c in api.calls], [
            ('PUT', f'/repos/{w.FORK}/actions/workflows/{w.WORKFLOW}/disable'),
            ('DELETE', f'/repos/{w.FORK}/environments/{w.ENVIRONMENT}/secrets/{w.SECRET}')])

    def test_artifact_hash_protects_checked_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); directory = root / 'automation' / 'a097399'
            directory.mkdir(parents=True)
            (root / 'proof.txt').write_bytes(PROOF)
            verdict = {'file': w.PROOF_PATH, 'verdict': 'accepted',
                       'target': 'type_of% @OMA.S_oeis_a097399.main'}
            vb = json.dumps(verdict).encode(); (root / 'verdict.json').write_bytes(vb)
            cfg = dict(CFG, proof_file='proof.txt', verdict_file='verdict.json',
                       verdict_sha256=w.digest(vb))
            path = directory / 'config.json'; path.write_text(json.dumps(cfg))
            self.assertEqual(w.load_artifacts(path)[1], PROOF)
            (root / 'proof.txt').write_bytes(PROOF + b'changed')
            with self.assertRaisesRegex(w.Stop, 'checked artifact'):
                w.load_artifacts(path)

if __name__ == '__main__':
    unittest.main(verbosity=2)
