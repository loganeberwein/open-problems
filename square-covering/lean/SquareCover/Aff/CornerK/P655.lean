import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1746 : run (boxS T true true) 60 8699904 9142272 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1747 : run (boxS T true true) 60 8994816 8404992 147456 147456 0 8192 0x1030e7040c39e0107041e41304e041c1079c041c107904c138107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1748 : run (boxS T true true) 60 8994816 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
