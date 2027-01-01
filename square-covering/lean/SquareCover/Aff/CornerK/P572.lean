import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1532 : run (boxS T true true) 60 9142272 2654208 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1533 : run (boxS T true true) 60 9142272 3244032 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1534 : run (boxS T true true) 60 8552448 3833856 294912 294912 8192 16384 0x1304e041c10790c38107041e7041c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
