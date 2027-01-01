import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1553 : run (boxS T true true) 60 6193152 9142272 294912 294912 16384 24576 0x107041e041c1079041c10780c390107041e7030e4041c1079e7041c1078107041e4107041e0324041c1079c0900701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1554 : run (boxS T true true) 60 6635520 8552448 147456 294912 16384 24576 0x107041e08107041e40701e041c1079c2041c107901c078107041e79030e4c0c39381304e04c1390704c1381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
