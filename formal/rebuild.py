"""Build all local modules from a clean tree after provisioning the locked dependencies."""
import concurrent.futures as futures
import os
from pathlib import Path
import re
import subprocess

out = Path('.lake/build/lib/lean')
if out.exists():
    raise SystemExit('Use a fresh checkout with no local build output')
files = {'.'.join(p.with_suffix('').parts): p for p in Path('.').glob('*.lean')}
files.update({'Prism.' + p.stem: p for p in Path('Prism').glob('*.lean')})
deps = {key: set(re.findall(r'^import (\S+)', f.read_text(), re.M)) & files.keys()
        for key, f in files.items()}
jobs = int(os.environ.get('PRISM_JOBS', '2'))
(out/'Prism').mkdir(parents=True)
os.environ['LEAN_NUM_THREADS'] = '1'
def run(*args):
    print('Executing', *args, flush=True)
    subprocess.run(args, check=True)
def build(key):
    path = files[key]
    run('lean', '-DwarningAsError=true', '-o', str(out/path.with_suffix('.olean')), str(path))
    print('Built', key, flush=True)
run('lean', '--version')
done = set()
running = {}
with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    while deps or running:
        for key in list(deps):
            if deps[key] <= done and len(running) < jobs:
                running[pool.submit(build, key)] = key
                del deps[key]
        if not running:
            raise RuntimeError(deps)
        for task in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
            task.result()
            done.add(running.pop(task))
for name in ['Prism', 'Contract', 'Audit']:
    run('leanchecker', '-v', name)
print('PASS', len(done), 'modules')
