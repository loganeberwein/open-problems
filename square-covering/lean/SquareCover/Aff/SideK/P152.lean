import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p452 : run (boxS T true false) 60 8552448 2621440 294912 524288 32768 40960 0x107041e041c107904c138107041e70c3830e430e0c39e0c38107041e430e041c1079c20c390327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p453 : run (boxS T true false) 60 9142272 2621440 294912 524288 32768 40960 0x30e04c10790c38304e70c138107041e430e041c1079e0c3830e430e0c39c30e0c10790c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p454 : run (boxS T true false) 60 5013504 2359296 294912 262144 40960 49152 0x1304e04c390c8270c83241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
