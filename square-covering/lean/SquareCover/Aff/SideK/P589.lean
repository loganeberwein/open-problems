import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1698 : run (boxS T true true) 60 8699904 8552448 147456 294912 16384 24576 0x107041e041c1079041c107804e04c09390704c1380c393030e4e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1699 : run (boxS T true true) 60 8552448 9142272 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e00724041c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
