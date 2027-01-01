import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p435 : run (boxS T true false) 60 8552448 524288 294912 524288 24576 32768 0x107041e041c1079041c1078107041e70c3830e430e0c39e04c09381304e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p436 : run (boxS T true false) 60 9142272 524288 294912 524288 24576 32768 0x30e041c10790c38107041e70c1078107041e43041e041c1079e04c1381304e4c1304e04c1393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
