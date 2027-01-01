import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p282 : run (boxS T true false) 60 2064384 3670016 294912 524288 24576 32768 0x1c0780701e700701e01c079e0c3830e430e0c39c304e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p283 : run (boxS T true false) 60 2654208 3670016 294912 524288 24576 32768 0x1c0780701e700701e01c079e0c3830e4209c30e0c3903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p284 : run (boxS T true false) 60 3244032 3670016 294912 524288 24576 32768 0xc9c0780701e700701e01c079e0c3830e41c30e0c39027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
