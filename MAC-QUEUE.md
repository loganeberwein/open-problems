# Mac build queue

Machine: macOS 12, 8 GB RAM, 2 cores. Run one job at a time. RAM figures are estimates unless marked measured, and no command below has been run on macOS.

## Session 1

Setup once: install `elan`, clone this repo, `pip3 install psutil`. Each Lean project downloads its own Mathlib cache (several GB each). It is not known whether the Lean v4.38.0-rc2 binaries run on macOS 12; check `lean --version` in the project folder first.

### 1. #1141 analytic chain (`erdos-1141/analytic/`), never compiled

**Status (2027-01-01): built and checked.** All four files compile; 91 named declarations and `LFunction_eq_zero_re` use only `propext`, `Classical.choice`, `Quot.sound`. GRH compiled from source; Mathlib and TauCeti compiled files from their published caches. **Paper threshold not changed:** `partial/1141/paper/erdos1141.tex` proves 1,499,758,878 by its own argument (Lippmann–McGown), and the `sweepC.py`/`sweepD.py` scripts and the paper that give 1,245,325,849 are not in this repository. That edit needs those files.

Peak about 2.5 GB (about 2 GB per Lean process, measured on Windows). The TauCeti dependency is not in the Mathlib cache: about 1,160 of its modules compile locally, which takes hours.

```sh
cd erdos-1141/analytic
lake update
git diff --stat lake-manifest.json    # should be unchanged: GRH cd181234, TauCeti 234714a1, Mathlib 3b556f81
lake exe cache get
python3 build_serial.py --list
python3 build_serial.py
```

Use `build_serial.py`, not `lake build`: Lake has no job limit and starts many Lean processes. The script has been tested only on a toy module tree, never on this project: its `--list` step did not finish on the Windows hard disk.

Then:
- Fix compile errors without weakening any statement.
- Run `#print axioms` on every declaration in the four files, and say what the GRH dependency contributes. Only `propext`, `Classical.choice`, `Quot.sound` are acceptable.
- Only after `fejer_lower_bound` and `lemmaA_input` build: change the paper's threshold to 1,245,325,849 and its "written but not yet compiled" wording.

### 2. Theorem A: the degree-5 `NoTwelve` certificate

Lean project `hypergraph-transversals/lean` (v4.37.1). Generation peaks at about 3 GB with one worker; kernel checking of one piece was not measured, expect 2 to 4 GB. The kernel check was estimated at about 74 minutes of kernel time on the Windows PC; expect longer here, plus generation. Allow 6 GB of disk for `Hypergraph5/NT/Data/` (3 GB at 51 of 75 sub-cases).

```sh
git clone https://github.com/marijnheule/drat-trim ~/drat-trim && make -C ~/drat-trim
cd hypergraph-transversals/lean
lake exe cache get
lake build Hypergraph5.NT.Run Hypergraph5.NT.Reduce
DRAT_TRIM=$HOME/drat-trim/drat-trim NT_WORKERS=1 NT_JOB_MB=3000 python3 scripts/nt_gen.py
python3 scripts/nt_check.py
```

State:
- `nt_check.py` checks the pieces one at a time and skips those already built. It can run after generation has finished.
- On Windows, generation reached 51 of 75 sub-cases in `scripts/nt_splits.json`, and 4 files were kernel-checked. The data is not in the repo; regenerate all of it.
- An earlier version of the generator raised `MemoryError` (27 GB private) because it held all starting clauses and proofs in one Python process. The script here rebuilds starting clauses on demand, runs one process per sub-case, splits a sub-case that exceeds `NT_JOB_MB` or 50 MB of proof, and writes pieces to disk as it goes. Whether that is enough for the remaining 24 sub-cases is untested. A lower `NT_JOB_MB` can create more splits.
- **Still to write:** the final module that proves `NoTwelve` from `noTwelve_maxDegree_four` (`Indep4.lean`), `NT.exists_model` (`NT/Reduce.lean`) and the `unsat` theorem of every sub-case, combining split cases. Then use it to drop the `h12 : NoTwelve` hypothesis from `theoremA`, `fiveUniform_143` and `fourRegular_143`, and add the results to `AxiomCheck.lean`.
- `NT/Enc.lean`, `NT/Reduce.lean` and `NT/Run.lean` compiled against an older `Indep4.lean`; they have not been built against the one in the repo.

### 3. #1141 covering chunks (`partial/1141/covering/`)

Generation: under 1 GB, seconds, 264 MB of disk. Kernel check: about 1 to 2 GB per chunk (not measured), projected about 80 minutes of kernel time in total, 159 independent chunks of about 30 s (timed on Lean 4.24.0).

```sh
cd partial/1141/covering
cc -O3 -o tree tree.c && mkdir -p cert && ./tree 1499758878 cert 100000
shasum -a 256 -c chunk_sha256.txt
```

These chunks cover even n up to 1,499,758,878, which includes the new threshold 1,245,325,849, so they need no regeneration. **Still to write:** the Lean checker. `CERT_FORMAT.md` describes the line types; the walk over residue classes must be generated inside Lean so that completeness is not taken from the data, and records should be packed into `Nat` literals.

### 4. T3, remaining sections (`clique-factors/lean`)

Peak under 4 GB (one module). Done and committed: sections 0, 1, 2.1, 2.2, 2.4(b) of `clique-factors/notes/T3-ALL-M-PROOF.md` (`CliqueFactors/Three/`). No unfinished Lean file was left behind. Remaining: 2.3, 2.5 to 2.8, Lemma K+ (section 3), sections 4 to 8.

```sh
cd clique-factors/lean
lake exe cache get
lake build
```

### 5. BKT(r,5) in Lean

Write the plan with an estimated kernel cost and get Logan's approval before starting any proof or certificate run. RAM not estimated.

Ingredients: Theorem R′ for m = 5; the repaired Lemma K; sections 2 and 3 (the a = 3 count); U2.1; LRAT certificates for r ≤ 6 (r ≤ 4 can use the referee's lemma-free encoding); and the a = 2 bound, the main gap, which rests on CP-SAT runs without proof logs. For a = 2, either re-encode the count as SAT with an LRAT proof per structure class, or make it a finite decidable check in Lean.

Referee scripts: `clique-factors/notes/referee/m5-final-v5/`. In `notes/M5-ALL-R-PROOF.md`, the large-r bounds for a = 2 are now 361 and 534 (excess bound 30); the intermediate counts in that paragraph still need rederiving.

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
