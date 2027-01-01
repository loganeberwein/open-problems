import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1247 : run (boxS T true true) 60 3096576 8552448 147456 294912 0 8192 0x107041e02409c090279040c39c1030e7801c0790c3830e04c13930c381304e4e700701e430e0c381304e4c30e04c13939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1248 : run (boxS T true true) 60 3391488 8552448 147456 294912 0 8192 0x107041e041c1079040c39c1030e7801c0790c3830e04c13930c381304e4e700701e430e0c381304e4c30e04c13939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
