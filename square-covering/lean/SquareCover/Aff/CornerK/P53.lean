import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p150 : run (boxS T true false) 60 2654208 1572864 294912 524288 0 8192 0x30e041c10790c38107041e70c38107041e4070e041c1079e041c10781082704209e4209320824c39c3204c39030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p151 : run (boxS T true false) 60 3244032 1310720 294912 262144 0 8192 0x30e041c10790c38107041e70c078107041e408270824209e042039c2090830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
