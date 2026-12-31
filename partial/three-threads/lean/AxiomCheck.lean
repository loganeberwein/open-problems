/- Axioms of the theorems in the Mathlib files that the README lists as Lean-verified.
Compile `ThreeRow`, `BoxLemma`, `Shapes`, `ThreeRows`, `ChainBox` first. -/
import ThreeRows
import ChainBox

#print axioms BoxProof.step_good
#print axioms BoxProof.step_mono
#print axioms BoxProof.raise_interlace
#print axioms BoxProof.box_family
#print axioms NaturalDescents.box
#print axioms NaturalDescents.three_rows
#print axioms NaturalDescents.chain_box
