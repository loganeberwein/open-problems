import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1070 : run (boxS T true false) 60 9142272 3407872 294912 262144 24576 32768 0x3041e041c10790c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1071 : run (boxS T true false) 60 9142272 3932160 294912 262144 24576 32768 0x1c07800e700c39e700701e00e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1072 : run (boxS T true false) 60 5013504 3670016 294912 524288 32768 40960 0x1c078107041e4107041e041c1079c0701e0841c100e79040e039c30e0c390c8327810380e70c3830e4320c9e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
