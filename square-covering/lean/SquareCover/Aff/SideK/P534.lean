import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1547 : run (boxS T true true) 60 5750784 8552448 147456 294912 16384 24576 0x107041e0107041e430e041c1079c041c10790c38107041e79024c09381304e04c1390704c1381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1548 : run (boxS T true true) 60 5603328 9142272 294912 294912 16384 24576 0x107041e041c1079041c10780900701e702401c079e7041c1078107041e4107041e02401c079c0900701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
