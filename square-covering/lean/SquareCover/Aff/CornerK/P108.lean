import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p292 : run (boxS T true false) 60 4276224 3407872 147456 262144 32768 40960 0x701e0c38241c30e107904c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p293 : run (boxS T true false) 60 4571136 3407872 147456 262144 32768 40960 0xc10783041e70209320824c9e0380e4301e0c39c070e041c093904c8790c83241c138320c9304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p294 : run (boxS T true false) 60 4423680 3932160 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
