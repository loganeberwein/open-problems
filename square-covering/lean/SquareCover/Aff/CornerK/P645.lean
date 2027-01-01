import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1724 : run (boxS T true true) 60 7815168 8552448 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790c38107041e70107041e430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1725 : run (boxS T true true) 60 8110080 8404992 147456 147456 0 8192 0x1027208421c9041c821070e7040c9e0107041e41304e041c1079c041c107904c138107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
