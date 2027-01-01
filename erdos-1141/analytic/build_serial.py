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

PACKAGES = ['.'] + sorted(glob.glob('.lake/packages/*'))


def source_dirs(pkg):
    """The package root plus any `srcDir` its lakefile declares (GRH keeps sources in src/)."""
    dirs = ['.']
    for name in ('lakefile.toml', 'lakefile.lean'):
        path = os.path.join(pkg, name)
        if os.path.exists(path):
            with open(path, encoding='utf-8') as f:
                dirs += re.findall(r'^\s*srcDir\s*(?:=|:=)\s*"([^"]+)"', f.read(), re.M)
    return list(dict.fromkeys(os.path.normpath(os.path.join(pkg, d)) for d in dirs))


SOURCES = [(pkg, src) for pkg in PACKAGES for src in source_dirs(pkg)]
HEADER = re.compile(r'^(?:module|prelude|(?:public\s+)?(?:meta\s+)?import\s.*)$')
TOOLCHAIN = ('Init', 'Std', 'Lean', 'Lake', 'Leanc')
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)', re.M)


@functools.lru_cache(maxsize=None)
def find(mod):
    rel = mod.replace('«', '').replace('»', '').replace('.', os.sep)
    for pkg, src in SOURCES:
        if os.path.exists(os.path.join(src, rel + '.lean')):
            return pkg, src, rel
    # Anything else must come with the toolchain; otherwise `lake build` would compile it in parallel.
    if mod.split('.')[0] not in TOOLCHAIN:
        sys.exit('cannot find the source of module ' + mod)
    return None


def header_imports(text):
    """The imports in a file header, ignoring comments (which may contain lines starting `import`)."""
    code, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == '/-':
            depth, i = depth + 1, i + 2
        elif two == '-/' and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif two == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            code.append(text[i])
            i += 1
        if not depth and i and text[i - 1] == '\n':
            # stop at the first line that is not part of a header
            last = ''.join(code).rstrip().rsplit('\n', 1)[-1].strip()
            if last and not HEADER.match(last):
                break
    return IMPORT.findall(''.join(code))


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
        _, src, rel = find(mod)
        with open(os.path.join(src, rel + '.lean'), encoding='utf-8') as f:
            deps = header_imports(f.read())
        stack.append((mod, True))
        stack.extend((d, False) for d in deps)
    return order


def built(mod):
    pkg, _, rel = find(mod)
    return os.path.exists(os.path.join(pkg, '.lake', 'build', 'lib', 'lean', rel + '.olean'))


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
