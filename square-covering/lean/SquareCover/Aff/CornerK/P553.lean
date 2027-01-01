import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1476 : run (boxS T true true) 60 8921088 3686400 73728 147456 0 4096 0x107041e4041c1079c041c10790107041e790041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1477 : run (boxS T true true) 60 9068544 3686400 73728 147456 0 4096 0x107041e4041c1079c041c10790107041e790041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1478 : run (boxS T true true) 60 8994816 3686400 147456 147456 4096 8192 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
