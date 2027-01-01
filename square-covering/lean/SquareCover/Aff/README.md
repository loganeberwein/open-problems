**Status: not compiled here. Nothing in this folder counts as proved.**

Build order (from `square-covering/lean`):

1. `lake build SquareCover.Sound.AffLarge` (one file needs up to 9 GB of memory).
2. The 2,083 `CornerK` and 949 `SideK` files, independent of each other, about 12 to 13 core-hours
   and 1.5 to 4 GB each.
3. `lake build SquareCover.Aff.Large`, then `lake env lean K10AxiomCheck.lean`, which must list only
   `propext`, `Classical.choice`, `Quot.sound`.

Regenerate the kernel files, the glue and `Large.lean` (they are included): in `lean/gen/aff`,
`python3 genaff.py . ../../SquareCover`.

Second-order checker for k ≥ 10 (Sections H and S of the notes). `Check.lean` is the checker, `Corner.lean` and `Side.lean` the packed
tables, `CornerK/`, `SideK/` the kernel theorems, `CornerGlue*`, `SideGlue*`, `CornerRoots`, `SideRoots` the gluing, `Large.lean` the result.
All but the first four are written by `gen/aff/genaff.py`. `gen/aff/NativeCheck.lean` runs the same functions as compiled code.
