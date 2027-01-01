import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4744 : run (boxR T) 60 917504 1179648 131072 131072 360448 368640 0x30e0c908270c82421e08241c21079041c10781070e7038241c30e0907810704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4745 : run (boxR T) 60 851968 1376256 65536 65536 360448 368640 0x30e0c390c07830e70c80701e40701e04c139e0c13830e4209c107041e0c39038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4746 : run (boxR T) 60 851968 1507328 65536 65536 360448 368640 0x90830e7024209e0830e430e0c079c20390c3810701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
