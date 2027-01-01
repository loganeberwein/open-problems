"""Build the project one module at a time, so that only one Lean process runs.

Lake has no job limit. This walks the import graph and asks `lake build` for one module only
after everything it imports has been built. Run it in this folder, after `lake exe cache get`.

    python3 build_serial.py --list    show what is left to build
    python3 build_serial.py           build it
"""
import functools
import glob
import os
import re
import subprocess
import sys

ROOTS = ['.'] + sorted(glob.glob('.lake/packages/*'))
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)', re.M)


@functools.lru_cache(maxsize=None)
def find(mod):
    rel = mod.replace('«', '').replace('»', '').replace('.', os.sep)
    for root in ROOTS:
        if os.path.exists(os.path.join(root, rel + '.lean')):
            return root, rel
    return None  # part of the toolchain


def closure(top):
    """The unbuilt modules `top` depends on, dependencies first.

    A built module is not opened: everything it imports is already built.
    """
    seen, order, stack = set(), [], [(top, False)]
    while stack:
        mod, ready = stack.pop()
        if ready:
            order.append(mod)
            continue
        if mod in seen or not find(mod) or built(mod):
            continue
        seen.add(mod)
        root, rel = find(mod)
        with open(os.path.join(root, rel + '.lean'), encoding='utf-8') as f:
            deps = IMPORT.findall(f.read())
        stack.append((mod, True))
        stack.extend((d, False) for d in deps)
    return order


def built(mod):
    root, rel = find(mod)
    return os.path.exists(os.path.join(root, '.lake', 'build', 'lib', 'lean', rel + '.olean'))


todo = closure('Erdos1141Analytic')
print(len(todo), 'modules to build', flush=True)
if '--list' in sys.argv:
    print('\n'.join(todo))
    sys.exit()
for n, mod in enumerate(todo, 1):
    print('%d/%d %s' % (n, len(todo), mod), flush=True)
    if subprocess.run(['lake', 'build', '+' + mod]).returncode:
        sys.exit('FAILED at ' + mod)
print('DONE')
