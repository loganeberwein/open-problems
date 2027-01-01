import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1457 : run (boxS T true true) 60 8478720 3686400 73728 147456 0 4096 0x107041e4041c1079c041c10790107041e790041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1458 : run (boxS T true true) 60 8404992 3686400 147456 147456 4096 8192 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1459 : run (boxS T true true) 60 8331264 3981312 73728 147456 0 4096 0x41e0090272402409c9c90802409c90090272727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1460 : run (boxS T true true) 60 8478720 3981312 73728 147456 0 4096 0x107041e4041c1079c041c10790107041e790041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
