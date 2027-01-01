import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p983 : run (boxS T true true) 60 8552448 884736 294912 294912 16384 24576 0x1c07901c078107041e7010701e4070e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p984 : run (boxS T true true) 60 8994816 294912 147456 294912 16384 24576 0x9300e4e0c3830e40c39c30e0c39030e79024c0c393830e0c39070c3830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p985 : run (boxS T true true) 60 9289728 294912 147456 294912 16384 24576 0x1304e0c3830e40c39c30e0c39030e7904c13830e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
