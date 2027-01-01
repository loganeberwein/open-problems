import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p293 : run (boxS T true false) 60 8552448 786432 294912 262144 16384 24576 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7041c3820c9083270e41070e03240c9c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p294 : run (boxS T true false) 60 9142272 262144 294912 262144 16384 24576 0x1030e7040c39e0430e01c079c10c380701e793040c39c1030e7810c380701e70430e01c079e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
