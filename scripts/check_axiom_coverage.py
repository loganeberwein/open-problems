#!/usr/bin/env python3
"""Fail if a theorem named in a README or paper is missing from that project's AxiomCheck.lean.

    python scripts/check_axiom_coverage.py              coverage only (no Lean needed)
    python scripts/check_axiom_coverage.py --run        also run AxiomCheck.lean (after `lake build`)
                                                        and list the axioms of each named theorem
    python scripts/check_axiom_coverage.py --run NAME   restrict to projects whose folder contains NAME
"""
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PROJECTS = {
    'hypergraph-transversals': ['papers/tuza-constant-five', 'papers/degree-three-hypergraphs'],
    'clique-factors': ['papers/clique-factors'],
    'type-b-moduli': ['papers/type-b-moduli'],
    'square-covering': ['papers/square-covering'],
    '1139': ['papers/erdos-1139'],
    'partial/book-ramsey-3-11': [],
    'partial/erdos-sos-alternative-proof': [],
    'partial/three-threads': [],
}
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*'
                  r'(?:theorem|lemma)\s+([^\s({\[:]+)', re.M)


def read(path):
    with open(path, encoding='utf-8') as f:
        return f.read()


def last(name):
    return name.split('.')[-1]


def declared(lean_dir):
    names = set()
    for f in glob.glob(os.path.join(lean_dir, '**', '*.lean'), recursive=True):
        rel = os.path.relpath(f, lean_dir).replace('\\', '/')
        if rel.startswith('.lake/') or '/Data/' in rel or rel == 'Statement.lean':
            continue
        names.update(last(n) for n in DECL.findall(read(f)))
    return names


def named_in(path, theorems):
    text = read(path)
    if path.endswith('.tex'):
        tokens = re.findall(r'\\(?:lean|texttt)\{((?:[^{}]|\\_)*)\}', text)
        tokens = [t.replace('\\_', '_').replace('\\allowbreak', '') for t in tokens]
    else:
        tokens = re.findall(r'`([^`\n]+)`', re.sub(r'```.*?```', '', text, flags=re.S))
    tokens = [t.split(' : ')[0] for t in tokens]          # `name : statement`
    return {t.strip() for t in tokens
            if re.fullmatch(r"[\w.'\u0370-\u03ff\u2080-\u209f]+", t.strip())
            and last(t.strip()) in theorems and t.strip() not in ALLOWED}


def covers(checked, name):
    return any(c == name or c.endswith('.' + name) for c in checked)


def check_files(lean_dir):
    return sorted(glob.glob(os.path.join(lean_dir, '*AxiomCheck*.lean')))


def axiom_report(lean_dir):
    code, stdout = 0, ''
    for f in check_files(lean_dir):
        out = subprocess.run(['lake', 'env', 'lean', os.path.basename(f)], cwd=lean_dir,
                             capture_output=True, text=True, encoding='utf-8')
        code, stdout = code or out.returncode, stdout + out.stdout
    report = {}
    for name, axioms in re.findall(r"'([^\n]+?)' depends on axioms: \[([^\]]*)\]", stdout):
        report[name] = sorted(a.strip() for a in axioms.split(',') if a.strip())
    for name in re.findall(r"'([^\n]+?)' does not depend on any axioms", stdout):
        report[name] = []
    return code, report, stdout


def main():
    run = '--run' in sys.argv
    only = [a for a in sys.argv[1:] if not a.startswith('-')]
    failed = False
    for project, papers in PROJECTS.items():
        if only and not any(o in project for o in only):
            continue
        lean_dir = os.path.join(ROOT, project, 'lean')
        theorems = declared(lean_dir)
        docs = [os.path.join(ROOT, project, 'README.md'), os.path.join(lean_dir, 'README.md'),
                os.path.join(ROOT, 'README.md')]
        docs += [os.path.join(ROOT, p, 'paper.tex') for p in papers]
        listed = {}
        for doc in docs:
            if not os.path.exists(doc):
                continue
            for name in named_in(doc, theorems):
                listed.setdefault(name, []).append(os.path.relpath(doc, ROOT).replace('\\', '/'))
        checked = {n for f in check_files(lean_dir)
                   for n in re.findall(r'^#print axioms\s+(\S+)', read(f), re.M)}
        missing = sorted(n for n in listed if not covers(checked, n))
        print(f'== {project}: {len(listed)} theorems named, {len(missing)} missing from AxiomCheck.lean')
        for name in missing:
            print(f'   MISSING {name}  ({", ".join(sorted(listed[name]))})')
        failed |= bool(missing)
        if not run or not checked:
            continue
        code, report, output = axiom_report(lean_dir)
        if code != 0:
            print(f'   AxiomCheck.lean failed with exit code {code}')
            print(output[-2000:])
            failed = True
        for name in sorted(listed):
            hits = [k for k in report if k == name or k.endswith('.' + name)]
            if not hits:
                print(f'   NO OUTPUT {name}')
                failed = True
            for key in sorted(hits):
                print(f'   {key}: {", ".join(report[key]) or "(none)"}')
        extra = sorted(k for k, v in report.items() if set(v) - ALLOWED)
        for key in extra:
            print(f'   NOT ALLOWED {key}: {", ".join(report[key])}')
        failed |= bool(extra)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    sys.exit(main())
