import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4797 : run (boxR T) 60 655360 786432 131072 262144 368640 376832 0x30e0c390c3830e70c3830e430e0c079e0c383041e430e0c39c1070409e0409c10827904c20907809070380e4209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4798 : run (boxR T) 60 917504 786432 131072 262144 368640 376832 0x20908270841e08421c1079082421c107810704e70841c13830e430e0c39e041c1381070e41070e04c39c30e0c390c830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
