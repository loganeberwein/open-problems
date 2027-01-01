import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1201 : run (boxS T true true) 60 9068544 4644864 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1202 : run (boxS T true true) 60 9068544 4644864 73728 73728 22528 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1203 : run (boxS T true true) 60 9216000 4202496 73728 73728 16384 20480 0x1070241e0c381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
