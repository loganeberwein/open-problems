import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1113 : run (boxS T true true) 60 4276224 294912 147456 294912 0 8192 0x41e041c2041c107908107041e79020c39c10830e7810c380701e708107041e40701e042039c1083279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1114 : run (boxS T true true) 60 4571136 294912 147456 294912 0 8192 0x41c1079020c39c0830e7810c380701e70430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
