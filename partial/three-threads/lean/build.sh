#!/bin/bash
# usage: LEAN=/path/to/lean-4.37.1/bin/lean ./build.sh     compiles every core-Lean file; MathlibStatements.lean is not compiled
LEAN=${LEAN:-lean}; export LEAN_PATH=.
for f in PolyCheck FourRowChain FourRowSigns FourRowWide FourRowFamilies ThreeRow FourRowOne FourRowTwo TwoCorner ThreeRowCorners NearRectangles StembridgeStatements; do
  s=$(date +%s); $LEAN -o $f.olean $f.lean > /tmp/$f.out 2>&1; r=$?; echo "$f exit $r, errors $(grep -c 'error' /tmp/$f.out), sorry $(grep -c "uses .sorry" /tmp/$f.out), $(( $(date +%s)-s )) s"
done
echo 'import FourRowSigns
import FourRowWide
import FourRowFamilies
#print axioms FourRowAll.decomposition
#print axioms FourRowAll.N1_nonneg
#print axioms FourRowAll.decomposition_wide
#print axioms FourRowAll.G_aaab' > /tmp/Ax.lean; $LEAN /tmp/Ax.lean
