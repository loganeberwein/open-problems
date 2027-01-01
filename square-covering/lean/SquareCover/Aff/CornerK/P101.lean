import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p275 : run (boxS T true false) 60 3833856 3670016 294912 524288 16384 24576 0x30e41c0c3907830e0c39070c3830e41e700c3907030e41e0c383241c21079e0c3830e41c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p276 : run (boxS T true false) 60 4423680 3407872 294912 262144 16384 24576 0x30e0c390c83270c8324e0c3830e4320c9c321390c3832704c3830e421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p277 : run (boxS T true false) 60 4276224 3932160 147456 262144 16384 24576 0x7021e413204c9c0c39078070e041c20939070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
