#!/usr/bin/env python3
"""Write the Lean files that check the side inequality at the angles of side_angles.json.

Untrusted: the kernel rechecks every angle, and the covering of the tilt interval is checked in Lean.
"""
import json, os
from fractions import Fraction as F

here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'SquareCover', 'Layer', 'Side', 'Data')
data = json.load(open(os.path.join(here, 'side_angles.json')))
angles = sorted(((F(t), F(d)) for t, d in data['angles']), key=lambda x: x[0] - x[1])

reach = F(1, 50)
for t, d in angles:
    assert t - d <= reach, ('gap', float(reach), float(t - d))
    reach = max(reach, t + d)
assert reach >= F(207107, 500000), float(reach)

rows = []
for t, d in angles:
    a = 2 * d
    rows.append((t.numerator, t.denominator, a.numerator, a.denominator))

PER = 32
chunks = [rows[i:i + PER] for i in range(0, len(rows), PER)]
os.makedirs(out, exist_ok=True)
for k, ch in enumerate(chunks):
    lines = ['import SquareCover.Layer.Side.Check', '',
             f'namespace SquareCover.Layer.Side.Data.S{k}', '']
    for i, (p, r, dn, dd) in enumerate(ch):
        lines.append(f'theorem a{i} : check frOps (angleData {p} {r} {dn} {dd}) = true := by decide +kernel')
    lines += ['', 'def L : List (Nat × Nat × Nat × Nat) :=',
              '  [' + ',\n   '.join(f'({p}, {r}, {dn}, {dd})' for p, r, dn, dd in ch) + ']', '',
              'theorem ok : ∀ x ∈ L, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=']
    term = 'List.forall_mem_nil _'
    for i in reversed(range(len(ch))):
        term = f'List.forall_mem_cons.2 ⟨a{i},\n  {term}⟩'
    lines += ['  ' + term, '', f'end SquareCover.Layer.Side.Data.S{k}', '']
    open(os.path.join(out, f'S{k}.lean'), 'w', encoding='utf-8', newline='\n').write('\n'.join(lines))

n = len(chunks)
lines = [f'import SquareCover.Layer.Side.Data.S{k}' for k in range(n)]
lines += ['', 'namespace SquareCover.Layer.Side.Data', '',
          '/-- `(p, r, dn, dd)`: `tan(θ/2) = p/r`, half-width `dn/(2 dd)`. -/',
          'def angles : List (Nat × Nat × Nat × Nat) :=',
          '  ' + ' ++ '.join(f'S{k}.L' for k in range(n)), '',
          'theorem angles_ok : ∀ x ∈ angles, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=']
# `angles` is a left-associated append, so combine the chunk lemmas in the same order
term = 'S0.ok'
for k in range(1, n):
    term = f'(List.forall_mem_append.2 ⟨{term},\n  S{k}.ok⟩)'
lines.append('  ' + term)
lines += ['', 'end SquareCover.Layer.Side.Data', '']
open(os.path.join(out, '..', 'Data.lean'), 'w', encoding='utf-8', newline='\n').write('\n'.join(lines))
print(len(rows), 'angles in', n, 'files')
