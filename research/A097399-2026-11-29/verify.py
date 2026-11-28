"""Run from the pinned project with `lake env python3 .../verify.py`.

Pass --fresh to rebuild every proof, including the eight kernel computations.
The default reuses existing objects whose sources and dependencies are older.
The final theorem is always recompiled and its axioms are audited.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

p = Path(__file__).resolve().parent
repo = p.parent.parent
env = dict(os.environ)
env['LEAN_PATH'] = str(p) + os.pathsep + env.get('LEAN_PATH', '')
fresh = '--fresh' in sys.argv
started = time.monotonic()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def compile_module(name, dependencies=(), force=False):
    src, obj = p / (name + '.lean'), p / (name + '.olean')
    inputs = [src] + [p / (d + '.olean') for d in dependencies]
    if not fresh and not force and obj.exists() and all(
        obj.stat().st_mtime >= f.stat().st_mtime for f in inputs
    ):
        print('CACHED', name, flush=True)
        return
    log = p / ('lean-' + name + '.log')
    with log.open('w') as out:
        r = subprocess.run(
            ['lean', '--root=' + str(p), '-o', str(obj), str(src)],
            env=env, stdout=out, stderr=subprocess.STDOUT,
        )
    output = log.read_text()
    print(name, output, flush=True)
    if r.returncode or 'sorryAx' in output:
        raise SystemExit('FAILED: ' + name)
    for axioms in re.findall(r'depends on axioms: \[(.*?)\]', output):
        if not {s.strip() for s in axioms.split(',') if s.strip()} <= allowed:
            raise SystemExit('UNEXPECTED AXIOMS: ' + name)

# The registration model copies the actual definitions, without its main sorry.
statement_file = repo / 'statements/oeis-a097399.lean'
if not statement_file.exists():
    statement_file = p / 'registration-statement.lean.txt'
statement = statement_file.read_text()
model = (p / 'RegistrationModel.lean').read_text()
ns = 'namespace OMA.S_oeis_a097399'
assert statement.split(ns)[1].split('theorem main')[0].strip() == \
    model.split(ns)[1].split('end OMA.')[0].strip()
proof = (p / 'RegistrationProof.lean').read_text()
original_type = statement.split('theorem main :')[1].split(':= by')[0]
verified_type = proof.split('theorem verified_main :')[1].split(':= by')[0]
assert ''.join(original_type.split()) == ''.join(verified_type.split())

for src in p.glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', src.read_text()), src

compile_module('Core')
compile_module('Numeric')
compile_module('Symmetry', ['Core', 'Numeric'])
compile_module('Series')
subprocess.run([sys.executable, str(p / 'build_chunks.py')] +
               (['--fresh'] if fresh else []), env=env, check=True)
compile_module('Chunk0', [f'SubChunk0{j}' for j in range(8)])
compile_module('Certified', ['Symmetry', 'Chunk0'])
compile_module('Bridge', ['Certified', 'Series'])
compile_module('RegistrationModel', ['Core'])
compile_module('RegistrationProof', ['RegistrationModel', 'Bridge'], force=True)
final_log = (p / 'lean-RegistrationProof.log').read_text()
assert "'OMA.S_oeis_a097399.verified_main' depends on axioms:" in final_log
manifest = {
    'lean_version': subprocess.check_output(['lean', '--version'], env=env, text=True).strip(),
    'result': 'PASS',
    'theorem': 'OMA.S_oeis_a097399.verified_main',
    'standard_axioms': sorted(allowed),
    'definition_and_proposition_match_registration': True,
    'sources_sha256': {f.name: hashlib.sha256(f.read_bytes()).hexdigest()
                       for f in sorted(p.glob('*.lean'))},
    'registration_sha256': hashlib.sha256(statement.encode()).hexdigest(),
    'elapsed_seconds': round(time.monotonic() - started, 2),
}
(p / 'verification.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('PASS: complete theorem, matching registration, audited axioms.', flush=True)
