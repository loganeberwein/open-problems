import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1707 : run (boxS T true true) 60 8404992 6045696 147456 147456 0 8192 0x10702409e0107041e4041c1079c041e02409c90107809027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1708 : run (boxS T true true) 60 8404992 6340608 147456 147456 0 8192 0x10702409e0107041e4041c1079c041e02409c90107809027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1709 : run (boxS T true true) 60 8699904 6193152 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
