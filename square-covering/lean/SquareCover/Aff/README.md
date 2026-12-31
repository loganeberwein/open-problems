Second-order checker for k ≥ 10 (Section H of the notes). Run from `lean/`:

`python3 gen/aff/genthm.py gen/aff/t3_corner.txt Corner 100 200 SquareCover/Aff/CornerK` (2083 files) and
`python3 gen/aff/genthm.py gen/aff/t3_side.txt Side 100 200 SquareCover/Aff/SideK` (949 files).

The output folder is cleared first, so give it a folder of its own. About 10 core-hours in all and about 4 GB per file, so limit
parallel builds by memory. `Corner.lean` and `Side.lean` are written by `gen/aff/mkdata.py gen/aff/measure.txt 0 269 100000 Corner`
and `… 1 0 1 Side`. `gen/aff/NativeCheck.lean` runs the same functions as compiled code.
