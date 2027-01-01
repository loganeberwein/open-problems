"""Kernel-check the files of Hypergraph5/NT/Data one at a time, in import order.

Waits for a case that is still being generated.  Skips files whose .olean is up to date.
"""
import glob
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nt_gen import ROOT, jobs  # noqa: E402

SRC = 'Hypergraph5/NT/Data'
OUT = '.lake/build/lib/lean/Hypergraph5/NT/Data'
os.chdir(ROOT)
os.makedirs(OUT, exist_ok=True)


def build(path):
    base = os.path.splitext(os.path.relpath(path, 'Hypergraph5'))[0]
    out = os.path.join('.lake/build/lib/lean/Hypergraph5', base)
    if os.path.exists(out + '.olean') and os.path.getmtime(out + '.olean') > os.path.getmtime(path):
        return
    t = time.time()
    r = subprocess.run(['lake', 'env', 'lean', '-o', out + '.olean', '-i', out + '.ilean', path],
                       capture_output=True, text=True, encoding='utf-8')
    print(os.path.basename(path), 'rc', r.returncode, '%ds' % (time.time() - t), flush=True)
    if r.returncode:
        print(r.stdout[-3000:], r.stderr[-3000:])
        sys.exit(1)


for cs, suffix, _ in jobs():
    name = 'C%d%s' % (cs, suffix)
    last = '%s/%s.lean' % (SRC, name)
    while not os.path.exists(last):
        time.sleep(30)
    time.sleep(5)
    parts = sorted(glob.glob('%s/%s_p*.lean' % (SRC, name)),
                   key=lambda p: int(re.search(r'_p(\d+)', p).group(1)))
    for f in parts + [last]:
        build(f)
    print('CASE', name, 'checked', flush=True)
print('ALL CHECKED')
