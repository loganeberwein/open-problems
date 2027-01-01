import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p632 : run (boxS T true false) 60 6193152 3407872 294912 262144 24576 32768 0x107041e041c09079041c1078107041e70241c0e0c3902780e0c3900e70c3830e430e0c39e4107041e041c203900e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p633 : run (boxS T true false) 60 6193152 3932160 294912 262144 24576 32768 0x1c078027020c39e7000e700c39e030e0c39c0c3813041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
