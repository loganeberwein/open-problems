import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p433 : run (boxS T true false) 60 6782976 2359296 294912 262144 24576 32768 0x30e04c10790c38304e70c138107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p434 : run (boxS T true false) 60 6782976 2883584 294912 262144 24576 32768 0x107041e041c10790c138107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p435 : run (boxS T true false) 60 7372800 2621440 294912 524288 24576 32768 0x30e0c10790c3830e70c38107041e430e04c1079e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
