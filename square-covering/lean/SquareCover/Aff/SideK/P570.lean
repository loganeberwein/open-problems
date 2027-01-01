import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1646 : run (boxS T true true) 60 9289728 5160960 147456 147456 20480 24576 0x107041e041c1079041c10781030e7040c39e7041c1078107041e4107041e040c39c1030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1647 : run (boxS T true true) 60 8994816 5455872 147456 147456 16384 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
