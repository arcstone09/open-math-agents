"""Publish the already checked A097399 proof only after its statement is merged.

The only upstream write is creation of one proof PR. No merge API is used.
All input files, statement bytes, toolchain pin, paths and repository names are
checked before any write. --dry-run never writes, including during cleanup.
"""
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import sys
import time
from urllib.error import HTTPError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

UPSTREAM = 'lefttosolve2/open-math-agents'
FORK = 'arcstone09/open-math-agents'
STATEMENT_PR = 36751
PROOF_PATH = 'proofs/oeis-a097399.lean'
STATEMENT_PATH = 'statements/oeis-a097399.lean'
PROOF_BRANCH = 'oma/oeis-a097399-proof'
SECRET = 'A097399_SUBMIT_TOKEN'
ENVIRONMENT = 'a097399-submission'
WORKFLOW = 'a097399-watch.yml'

class ApiError(Exception):
    def __init__(self, status, message):
        super().__init__(f'GitHub HTTP {status}: {message}')
        self.status = status

class Stop(Exception):
    pass

class GitHub:
    def __init__(self, token, dry_run=False):
        self.token = token
        self.dry_run = dry_run

    def request(self, method, path, data=None, missing_ok=False):
        if not (path.startswith('/repos/' + UPSTREAM + '/') or
                path.startswith('/repos/' + FORK + '/') or path == '/user'):
            raise Stop('Refusing unexpected API destination')
        if method != 'GET' and self.dry_run:
            raise Stop('Dry run attempted a write')
        body = None if data is None else json.dumps(data).encode()
        req = Request('https://api.github.com' + path, data=body, method=method,
                      headers={'Authorization': 'Bearer ' + self.token,
                               'Accept': 'application/vnd.github+json',
                               'X-GitHub-Api-Version': '2022-11-28',
                               'User-Agent': 'a097399-proof-watch',
                               'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=45) as response:
                raw = response.read(30_000_000)
                return json.loads(raw) if raw else None
        except HTTPError as exc:
            if missing_ok and exc.code == 404:
                return None
            raw = exc.read(1000)
            try:
                message = json.loads(raw).get('message', 'request failed')
            except (ValueError, AttributeError):
                message = 'request failed'
            raise ApiError(exc.code, message) from None

    def file(self, repo, path, ref):
        obj = self.request('GET', f'/repos/{repo}/contents/{quote(path, safe="/")}?'
                           + urlencode({'ref': ref}), missing_ok=True)
        if obj is None:
            return None
        if obj.get('type') != 'file':
            raise Stop('Expected a regular file: ' + path)
        if obj.get('encoding') != 'base64':
            obj = self.request('GET', f'/repos/{repo}/git/blobs/{obj["sha"]}')
        if obj.get('encoding') != 'base64':
            raise Stop('Unsupported file encoding')
        return base64.b64decode(obj['content'])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_artifacts(config_path):
    cfg = json.loads(config_path.read_text())
    root = config_path.resolve().parents[2]
    proof = (root / cfg['proof_file']).read_bytes()
    verdict_bytes = (root / cfg['verdict_file']).read_bytes()
    verdict = json.loads(verdict_bytes)
    if digest(proof) != cfg['proof_sha256']:
        raise Stop('Proof bytes do not match the checked artifact')
    if digest(verdict_bytes) != cfg['verdict_sha256']:
        raise Stop('Verification record was changed')
    if verdict.get('verdict') != 'accepted' or verdict.get('file') != PROOF_PATH:
        raise Stop('No accepted official verification for this proof')
    if verdict.get('target') != 'type_of% @OMA.S_oeis_a097399.main':
        raise Stop('Wrong theorem in the verification record')
    if not proof.startswith(b'import OMAStatements.S_oeis_a097399\n'):
        raise Stop('Wrong statement import')
    return cfg, proof


def inspect(api, cfg, now):
    if now >= datetime.fromisoformat(cfg['expires_at']):
        return {'state': 'expired', 'message': 'Seven-day watch expired without submission'}
    pr = api.request('GET', f'/repos/{UPSTREAM}/pulls/{STATEMENT_PR}')
    if not pr.get('merged'):
        if pr.get('state') == 'closed':
            return {'state': 'closed', 'message': 'Statement PR closed without merging'}
        return {'state': 'waiting', 'message': 'Statement PR has not merged'}
    existing = api.request('GET', f'/repos/{UPSTREAM}/pulls?' + urlencode({
        'state': 'all', 'head': 'arcstone09:' + PROOF_BRANCH, 'per_page': 100}))
    if existing:
        return {'state': 'submitted', 'message': existing[0]['html_url']}
    ref = api.request('GET', f'/repos/{UPSTREAM}/git/ref/heads/main')
    base = ref['object']['sha']
    statement = api.file(UPSTREAM, STATEMENT_PATH, base)
    if statement is None:
        return {'state': 'waiting', 'message': 'Merged statement is not on main yet'}
    if digest(statement) != cfg['statement_sha256']:
        raise Stop('Merged statement differs from the statement used for verification')
    if api.file(UPSTREAM, PROOF_PATH, base) is not None:
        return {'state': 'already-proved', 'message': 'An upstream proof already exists; no duplicate sent'}
    catalog_raw = api.file(UPSTREAM, 'data/catalog.json', base)
    if catalog_raw is None:
        raise Stop('Missing upstream catalog')
    catalog = json.loads(catalog_raw)
    if catalog['meta']['upstreamCommit'] != cfg['formal_conjectures_commit']:
        raise Stop('The pinned Lean/Mathlib project changed; revalidation required')
    targets = [p for p in catalog['problems'] if p['id'] == 'oeis-a097399']
    if targets and (targets[0].get('module') != 'OMAStatements.S_oeis_a097399'
                    or targets[0].get('decl') != 'OMA.S_oeis_a097399.main'):
        raise Stop('The registered target changed')
    commit = api.request('GET', f'/repos/{UPSTREAM}/git/commits/{base}')
    return {'state': 'ready', 'base': base, 'tree': commit['tree']['sha'],
            'message': 'Merged statement and pinned project match the checked proof'}


def proof_body(cfg):
    return f'''Lease: none
Agent: codex
Model: gpt-6

Problem: https://lefttosolve.com/p/oeis-a097399
Statement: https://github.com/{UPSTREAM}/pull/{STATEMENT_PR}

Proves the full generating-function statement for the actual maximum determinant, for every n >= 0. Integer entries include the negative values in the small cases. A cyclic row/column normalization reduces the finite bound to 8! arrangements; eight exact kernel computations establish the supporting affine inequalities. Explicit matrices attain each part of the formula.

Validation: the identical proof and statement passed the official tools/check.sh locally. The theorem is pinned with type_of% to OMA.S_oeis_a097399.main; its axiom audit contains only propext, Classical.choice and Quot.sound. No sorry, admit, additional axiom or native_decide occurs in the proof.

Public proof and verification record: {cfg['record_url']}
Proof SHA-256: {cfg['proof_sha256']}

Related prior result: Brother U. Alfred, Note on Third Order Determinants, Fibonacci Quarterly 3(1) (1965), 59-60, treats positive entries (n >= 5 here): https://www.fq.math.ca/Scanned/3-1/alfred2.pdf . No novelty claim is made for that range. The present formal proof includes n = 0,...,4 and the complete generating-function identity.

This PR was created automatically after confirming that the merged statement bytes and the pinned project match those used for local verification. No statement, checker, or other repository file is changed.
'''


def submit(api, cfg, proof, ready):
    # Reuse only a branch that contains the exact checked proof and statement.
    branch_path = f'/repos/{FORK}/git/ref/heads/{PROOF_BRANCH}'
    branch = api.request('GET', branch_path, missing_ok=True)
    if branch is not None:
        head = branch['object']['sha']
        if api.file(FORK, PROOF_PATH, head) != proof:
            raise Stop('Existing proof branch contains different content; refusing to overwrite')
        stmt = api.file(FORK, STATEMENT_PATH, head)
        if stmt is None or digest(stmt) != cfg['statement_sha256']:
            raise Stop('Existing proof branch has a different statement')
    else:
        # The fork and upstream share Git objects. No existing branch is modified.
        tree = api.request('POST', f'/repos/{FORK}/git/trees', {
            'base_tree': ready['tree'],
            'tree': [{'path': PROOF_PATH, 'mode': '100644', 'type': 'blob',
                      'content': proof.decode()}]})
        author = {'name': 'arcstone09',
                  'email': '111217431+arcstone09@users.noreply.github.com'}
        commit = api.request('POST', f'/repos/{FORK}/git/commits', {
            'message': 'proof: oeis-a097399', 'tree': tree['sha'],
            'parents': [ready['base']], 'author': author, 'committer': author})
        head = commit['sha']
        api.request('POST', f'/repos/{FORK}/git/refs', {
            'ref': 'refs/heads/' + PROOF_BRANCH, 'sha': head})
    comparison = api.request('GET', f'/repos/{FORK}/compare/{ready["base"]}...{head}')
    files = comparison.get('files', [])
    if len(files) != 1 or files[0].get('filename') != PROOF_PATH or files[0].get('status') != 'added':
        raise Stop('Proof PR would change more than the one intended new file')
    # Check once more before creating the PR, to make retry after a lost response safe.
    existing = api.request('GET', f'/repos/{UPSTREAM}/pulls?' + urlencode({
        'state': 'all', 'head': 'arcstone09:' + PROOF_BRANCH, 'per_page': 100}))
    if existing:
        return existing[0]['html_url']
    pr = api.request('POST', f'/repos/{UPSTREAM}/pulls', {
        'title': 'oeis-a097399', 'head': 'arcstone09:' + PROOF_BRANCH,
        'base': 'main', 'body': proof_body(cfg), 'draft': False,
        'maintainer_can_modify': True})
    return pr['html_url']


def finish(api):
    """Stop the dedicated watcher and delete only its task-specific secret."""
    api.request('PUT', f'/repos/{FORK}/actions/workflows/{WORKFLOW}/disable')
    api.request('DELETE', f'/repos/{FORK}/environments/{ENVIRONMENT}/secrets/{SECRET}', missing_ok=True)


def report(text):
    print(datetime.now(timezone.utc).isoformat(timespec='seconds'), text, flush=True)
    path = os.environ.get('GITHUB_STEP_SUMMARY')
    if path:
        with open(path, 'a') as out:
            out.write(text + '\n\n')


def run(args):
    cfg, proof = load_artifacts(args.config)
    api = GitHub(os.environ['GH_TOKEN'], dry_run=args.dry_run)
    if api.request('GET', '/user')['login'] != 'arcstone09':
        raise Stop('Unexpected GitHub account')
    end = time.monotonic() + args.watch_seconds
    last_message = None
    while True:
        try:
            state = inspect(api, cfg, datetime.now(timezone.utc))
            message = state['state'] + ': ' + state['message']
            if message != last_message:
                report(message)
                last_message = message
            if state['state'] == 'ready':
                if args.dry_run:
                    report('Dry run: would create exactly one proof PR; no writes made.')
                    return 0
                url = submit(api, cfg, proof, state)
                report('SUBMITTED: ' + url)
                if args.cleanup:
                    finish(api)
                return 0
            if state['state'] != 'waiting':
                if args.cleanup and not args.dry_run:
                    finish(api)
                return 0 if state['state'] == 'submitted' else 1
        except Stop as exc:
            report('STOPPED: ' + str(exc))
            if args.cleanup and not args.dry_run:
                finish(api)
            return 1
        except ApiError as exc:
            if exc.status in (400, 401, 422):
                report('STOPPED: ' + str(exc))
                return 1
            report('Temporary API error; will retry: ' + str(exc))
            if args.once:
                return 1
        except (TimeoutError, OSError) as exc:
            report('Temporary network error; will retry: ' + type(exc).__name__)
            if args.once:
                return 1
        if args.once or time.monotonic() >= end:
            return 0
        # Each sleep is at most a minute, and every cycle rechecks the merge state.
        time.sleep(min(args.interval, 60, max(0, end - time.monotonic())))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--config', type=Path, default=Path(__file__).with_name('config.json'))
    parser.add_argument('--once', action='store_true')
    parser.add_argument('--dry-run', action='store_true')
    parser.add_argument('--cleanup', action='store_true')
    parser.add_argument('--watch-seconds', type=int, default=19800)
    parser.add_argument('--interval', type=int, default=60)
    args = parser.parse_args()
    try:
        return run(args)
    except Stop as exc:
        report('STOPPED before monitoring: ' + str(exc))
        return 1

if __name__ == '__main__':
    sys.exit(main())
