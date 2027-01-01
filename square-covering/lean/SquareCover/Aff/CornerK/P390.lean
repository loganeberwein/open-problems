import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1068 : run (boxS T true false) 60 7667712 3670016 589824 524288 24576 32768 0x1c078070e700701e0c39e0c8324320c9c0e039080e7b00701e0c39c01c07830e7830e0c390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1069 : run (boxS T true false) 60 8552448 3670016 294912 524288 24576 32768 0x9c032780c3830e7030e0c39e700701e00c9c079e041c2090278107041e410702409e041c1079c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
