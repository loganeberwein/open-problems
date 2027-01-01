import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p636 : run (boxS T true false) 60 7962624 3670016 294912 524288 24576 32768 0x1c0780701e700701e01c079e0c3830e430e0c39c30e041c10790c38304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p637 : run (boxS T true false) 60 8552448 3407872 294912 262144 24576 32768 0x1070824209e030e4039c0e0c3903830e79041c209082780907030e4039e7041c381070e41070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
