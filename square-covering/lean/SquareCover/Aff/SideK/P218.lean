import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p630 : run (boxS T true false) 60 5750784 3538944 147456 131072 24576 32768 0x30e0c3903830e70c13813041e430e0c39e0c13813041e430e0c139c107041e041c10790c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p631 : run (boxS T true false) 60 5603328 3932160 294912 262144 24576 32768 0xc079c00701e7801c078107041e700701e041c1079e7000701e7001c079e00701e041c1079c01c078107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
