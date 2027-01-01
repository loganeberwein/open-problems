import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1415 : run (boxS T true true) 60 8699904 1474560 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1416 : run (boxS T true true) 60 8404992 1916928 147456 147456 0 8192 0x107041e0107041e4041c1079c20090272402409c9c90802409c900902727279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
