import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1524 : run (boxS T true true) 60 9289728 4423680 147456 294912 57344 65536 0x1304e04c1390704c107813041e42039e04c1078107041e40e0c39c107041e041c10790c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1525 : run (boxS T true true) 60 5013504 5013504 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
