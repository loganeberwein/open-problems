import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p291 : run (boxS T true false) 60 7962624 786432 294912 262144 16384 24576 0x30e0c1390c07830e70c38107041e40827040e039e04209c10380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p292 : run (boxS T true false) 60 8552448 262144 294912 262144 16384 24576 0x1030e7040c39e00e430e01c079c0c390c380701e793040c39c1030e780c90c38070e70430e0c39e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
