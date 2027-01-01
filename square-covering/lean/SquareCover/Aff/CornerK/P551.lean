import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1471 : run (boxS T true true) 60 8404992 4571136 147456 147456 0 8192 0x10702409e0107041e4041c1079c041e010724041c9c107901078041c9010727041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1472 : run (boxS T true true) 60 8626176 4276224 73728 147456 0 4096 0x701e04041c1079c10107041e7904c138041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
