"""Replay the archived complete proof using the pinned Lean/Mathlib checkout.

Run after tools/oma.sh setup. No network access, publication, or submission.
All outputs go into research/oeis-a400778/replay-build/.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent.parent
FC = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else REPO/'.oma/formal-conjectures'
BUILD = ROOT/'replay-build'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    manifest = json.loads((ROOT/'complete-proof-verification.json').read_text())
    actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=FC, text=True).strip()
    if actual != manifest['formal_conjectures_commit']:
        raise SystemExit('Pinned dependency commit does not match.')
    for name, expected in manifest['source_sha256'].items():
        if sha(ROOT/(name+'.lean')) != expected:
            raise SystemExit('Source differs from archived proof: '+name)
    statement = REPO/'statements/oeis-a400778.lean'
    if sha(statement) != manifest['statement_sha256']:
        raise SystemExit('Registered statement differs from archived target.')
    (BUILD/'OMAStatements').mkdir(parents=True, exist_ok=True)
    staged = BUILD/'OMAStatements/S_oeis_a400778.lean'
    staged.write_bytes(statement.read_bytes())
    env = os.environ.copy()
    env['LEAN_PATH'] = str(BUILD)+os.pathsep+env.get('LEAN_PATH', '')
    modules = [('OMAStatements/S_oeis_a400778', staged, BUILD)]
    modules += [(name, ROOT/(name+'.lean'), ROOT) for name in manifest['source_order']]
    for name, source, source_root in modules:
        log = BUILD/(name.replace('/', '_')+'.log')
        command = ['lake', 'env', 'lean', '-R', str(source_root), '-o',
                   str(BUILD/(name+'.olean')), str(source)]
        with log.open('w') as stream:
            result = subprocess.run(command, cwd=FC, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=1800)
        if result.returncode or (name != 'OMAStatements/S_oeis_a400778' and
                                 'sorryAx' in log.read_text()):
            raise SystemExit('Verification failed; inspect '+str(log))
        print(name+': PASS', flush=True)
    print((BUILD/'CompleteProofParts.log').read_text())


if __name__ == '__main__':
    main()
