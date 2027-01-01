# Mac queue

## Session 2 (square-covering and three-threads)

Machine: 8 GB RAM, 2 cores, macOS 12. "Fits" means a peak of about 5 GB or less.
Memory figures are from the package notes or estimates; none were measured for this list.
Run one Lean job at a time.

### Before anything

From the repository root:

```sh
cd square-covering/lean
lake --version      # must report Lean 4.37.1; not tested on macOS 12
lake exe cache get  # Mathlib v4.37.1 compiled files, several GB of disk
```

### 1. Compile the new three-threads files (never compiled)

Fits: yes. Peak about 2.5 GB (estimate). Expect errors to fix: none of these has been compiled.

From `square-covering/lean`:

```sh
T="$PWD/../../partial/three-threads/lean"; OUT="$HOME/tt-olean"; mkdir -p "$OUT"
for m in ThreeRow BoxLemma Lemma31 Shapes ThreeRows Columns Determinant; do
  lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -R \"$T\" -o \"$OUT/$m.olean\" \"$T/$m.lean\"" || { echo "STOP at $m"; break; }
done
```

When all seven compile: add `import Lemma31`, `Columns`, `Determinant` and `#print axioms` lines for
`step_real`, `step_real_mono`, `box_interleave`, `box_data`, `ppCount_transpose`, `three_columns`,
`ppCount_eq_omega`, `at_most_three_columns` to `AxiomCheck.lean` (check the namespaces in the files),
run `python3 scripts/check_axiom_coverage.py` from the root, and update rows 3.1, 3.3, 3.5 of
`partial/three-threads/README.md`. Until then they are not counted as proved.

### 2. Square covering k ≥ 10: the 3,032 kernel files

Fits: yes, one at a time. 1.5 to 4 GB each (only 6 of the files have been run, by the package author).
If a file goes over 5 GB, move it to GitHub Actions. 12 to 13 core-hours; allow more than half a day.

Do not use `lake build SquareCover.Aff.Large` on the Mac: it would run two of these at once.

From `square-covering/lean`:

```sh
for f in SquareCover/Aff/CornerK/*.lean SquareCover/Aff/SideK/*.lean; do
  m=$(echo "${f%.lean}" | tr / .)
  lake build "$m" >> "$HOME/v8-kernel.log" 2>&1 || echo "$m" >> "$HOME/v8-fail.log"
done
```

The loop can be stopped and started again; Lake skips what is built.

### 3. Square covering k ≥ 10: proof files and final theorem — GitHub Actions

Fits: **no**. One file in this step needs up to 9 GB (the notes do not say which). Do not run it on the Mac.

```sh
cd square-covering/lean
lake build SquareCover.Sound.AffLarge
lake build SquareCover.Aff.Large
lake env lean K10AxiomCheck.lean
```

The last two commands need the output of step 2 and of `AffLarge` on the same machine, so the Actions
job has to build the kernel files itself (split them over several jobs and collect the outputs), unless
the Mac's `.olean` files are shown to load there. The runner needs more than 9 GB of memory. No workflow
has been written.

`K10AxiomCheck.lean` must list only `propext`, `Classical.choice`, `Quot.sound`. Then: add the grid
lower bound for k ≥ 10 (as in `SquareCover/K5to9.lean`), list it in `K10AxiomCheck.lean`, and change
the READMEs to S(k² + 3) = k for every k ≥ 5, with k = 4 open and R. Chi's 3.0136 cover cited for k = 3.

### 4. S(k² + 2): the corner inequality, then the paper

Not written yet, so there is no build command. `SquareCover.Layer.CornerInequality` needs an integer
box certificate of about 3.6 million boxes. Time one chunk first; use symmetry only if it is proved.
Keep each file under 5 GB. Then combine into S(k² + 2) = k for all k ≥ 3, stating the range each part
covers, and update `papers/square-covering/paper.tex`, its PDF and the README. Cite Dósa–Lángi–Tuza
for k = 2.

### 5. Three threads: remaining targets (not written yet)

In this order; each is expected to fit (single Lean files, like step 1):

1. Theorems 3.6, 3.7, 3.8 (at most four rows or columns), from the four-row files.
2. Near-rectangle theorem: `NearRectangles.lean` (compiled, not yet in `AxiomCheck.lean`) plus the
   paper-only steps: the determinant evaluations, the two hypergeometric transformations, and
   identities to interlacing.
3. The (a,a,b) corner in row 2.
4. The long-cycle bridge.
5. Theorems 4.1, 4.2 and Proposition 4.4.
6. Stembridge 1.2–1.9.
7. Theorem 2.1 for n ≥ 128, with Zuo's theorem.

Conjectures stay conjectures. The q(5) SAT searches are parked.

### Not in the repository

`SquareCover/Grid12/K7`, `K8` and `Grid12Large.lean` (generated, untracked) remain only on the Windows
PC. No result marked [Proved] uses them.
