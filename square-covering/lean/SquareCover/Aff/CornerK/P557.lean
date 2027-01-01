import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1488 : run (boxS T true true) 60 8921088 4276224 73728 147456 0 4096 0x701e04041c1079c10107041e7904c138041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1489 : run (boxS T true true) 60 9068544 4276224 73728 147456 0 4096 0x701e04041c1079c10107041e7904c138041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1490 : run (boxS T true true) 60 8994816 4276224 147456 147456 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
