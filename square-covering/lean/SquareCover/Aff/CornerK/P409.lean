import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1115 : run (boxS T true true) 60 4423680 884736 294912 294912 0 8192 0x41c10790107041e70107810708107041e42041c1079e4041e041c2041c107908107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1116 : run (boxS T true true) 60 3833856 1769472 294912 589824 0 8192 0x1072041c1079041c8107041e70107041e4041c1079e041c8107041e41072041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
