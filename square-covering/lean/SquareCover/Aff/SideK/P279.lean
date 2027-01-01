import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p810 : run (boxS T true true) 60 2654208 6193152 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p811 : run (boxS T true true) 60 2654208 6782976 294912 294912 16384 24576 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p812 : run (boxS T true true) 60 3244032 6193152 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
