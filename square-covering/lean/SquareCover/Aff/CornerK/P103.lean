import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p280 : run (boxS T true false) 60 884736 3670016 294912 524288 24576 32768 0x1c027807021e70030e700c39e00e039c0c3830e79e04c1381304e430e0c39c1304e04c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p281 : run (boxS T true false) 60 1474560 3670016 294912 524288 24576 32768 0x1c0780701e700701e01c079e04c1381304e430e0c39c1304e04c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
