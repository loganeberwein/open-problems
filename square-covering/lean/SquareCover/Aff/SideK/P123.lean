import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p372 : run (boxS T true false) 60 9142272 1572864 294912 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e0c3830e40e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p373 : run (boxS T true false) 60 5308416 1572864 589824 524288 40960 49152 0x130e0c39070841e04c3b04c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p374 : run (boxS T true false) 60 6193152 1572864 294912 524288 40960 49152 0x30e0c390c3830e70c138304e430e0c39e0c83241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
