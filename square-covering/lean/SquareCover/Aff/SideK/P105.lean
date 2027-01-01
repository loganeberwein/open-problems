import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p321 : run (boxS T true false) 60 6193152 524288 294912 524288 32768 40960 0x10c384c30e1380c380701e7030e01c079e70430e130c384e030e01c079c0c380701e79e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p322 : run (boxS T true false) 60 6782976 524288 294912 524288 32768 40960 0x320c9320c8324c90c384c30e1380c380701e7030e01c079e70430e130c384e030e01c079c0c380701e79e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p323 : run (boxS T true false) 60 7372800 262144 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
