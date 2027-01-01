import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1437 : run (boxS T true true) 60 9068544 4497408 73728 73728 36864 40960 0x1304e041c10790704c1078107041e4039e041c1078107041e430e0c39c107041e041c10790c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1438 : run (boxS T true true) 60 9068544 4644864 73728 73728 36864 38912 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
