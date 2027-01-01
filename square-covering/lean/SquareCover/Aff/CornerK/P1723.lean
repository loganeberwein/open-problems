import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4557 : run (boxR T) 60 655360 1310720 131072 262144 344064 352256 0x209087082421e08241c2107904c1381304e708241c2090782107041e41304e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4558 : run (boxR T) 60 917504 1179648 131072 131072 344064 352256 0x30e0c390c8270c3830e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4559 : run (boxR T) 60 851968 1441792 65536 131072 344064 352256 0x320c9087082421e0c80e409c20907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
