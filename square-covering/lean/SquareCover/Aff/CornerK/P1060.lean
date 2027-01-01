import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2837 : run (boxR T) 60 1245184 1179648 65536 131072 163840 172032 0x301e0241c0c0824e084c139390c380930e7904c03907810708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2838 : run (boxR T) 60 1114112 1441792 65536 131072 163840 172032 0x1070e0c9043009e02039c0c3830e79c00e0c39c0c8780c87278030e0c39c0c8780c87270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
