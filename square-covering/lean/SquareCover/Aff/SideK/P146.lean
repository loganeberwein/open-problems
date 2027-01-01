import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p436 : run (boxS T true false) 60 7962624 2621440 294912 524288 24576 32768 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p437 : run (boxS T true false) 60 8552448 2359296 294912 262144 24576 32768 0x10702409e041c1079041c09078107041e70c381070e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p438 : run (boxS T true false) 60 8552448 2883584 294912 262144 24576 32768 0x107082409e041c039079041c090278107041e70c381070e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
