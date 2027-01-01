import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1730 : run (boxS T true true) 60 8404992 7225344 147456 147456 0 8192 0x10702409e0107041e4041c1079c041e02409c10790107809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1731 : run (boxS T true true) 60 8404992 7520256 147456 147456 0 8192 0x10702409e0107041e4041c1079c3202409c107903809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1732 : run (boxS T true true) 60 8699904 7372800 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
