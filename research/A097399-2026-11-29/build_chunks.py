"""Compile independent finite certificates with two local Lean processes.
Run through `lake env` so the pinned Mathlib search path is inherited.
Every accepted certificate is checked by the Lean kernel; no native_decide.
"""
import os, pathlib, subprocess, threading, time, sys, re
from concurrent.futures import ThreadPoolExecutor
p = pathlib.Path(__file__).resolve().parent
env = dict(os.environ)
env['LEAN_PATH'] = str(p) + os.pathsep + env.get('LEAN_PATH', '')
stop = threading.Event()
lock = threading.Lock()
tasks = [f'SubChunk0{j}' for j in range(8)]
if '--benchmark' in sys.argv:
    tasks = tasks[:2]
started = time.monotonic()
results = []
def worker(names):
    for name in names:
        if stop.is_set(): return
        src, obj = p/(name+'.lean'), p/(name+'.olean')
        if '--fresh' not in sys.argv and obj.exists() and obj.stat().st_mtime >= max(src.stat().st_mtime, (p/'Numeric.olean').stat().st_mtime):
            with lock: results.append(name); print('CACHED', name, flush=True)
            continue
        t = time.monotonic()
        with (p/('lean-'+name+'.log')).open('w') as log:
            try:
                r = subprocess.run(['lean','--root='+str(p),'-o',str(obj),str(src)], env=env,
                    stdout=log, stderr=subprocess.STDOUT, timeout=600)
                ok = r.returncode == 0
            except subprocess.TimeoutExpired:
                ok = False
        out = (p/('lean-'+name+'.log')).read_text()
        ax = re.findall(r'depends on axioms: \[(.*?)\]', out)
        allowed = {'propext', 'Classical.choice', 'Quot.sound'}
        audit = 'does not depend on any axioms' in out or (bool(ax) and all(set(a.strip() for a in line.split(',') if a.strip()) <= allowed for line in ax))
        ok = ok and audit
        with lock:
            if ok:
                results.append(name)
                print('PASS', name, f'{time.monotonic()-t:.1f}s', f'{len(results)}/{len(tasks)}', flush=True)
            else:
                stop.set(); print('FAIL', name, out[-2500:], flush=True)
        if not ok: return
with ThreadPoolExecutor(max_workers=2) as ex:
    futures = [ex.submit(worker,tasks[k::2]) for k in range(2)]
    for future in futures: future.result()
print('ELAPSED', round(time.monotonic()-started,1), 'seconds', flush=True)
sys.exit(0 if len(results)==len(tasks) else 1)
