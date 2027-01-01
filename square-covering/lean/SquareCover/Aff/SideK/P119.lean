import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p361 : run (boxS T true false) 60 6193152 1572864 294912 524288 24576 32768 0x30e041c10790c3810704e7041c13810704e4320c9e0c83241c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p362 : run (boxS T true false) 60 6782976 1572864 294912 524288 24576 32768 0x30e0c390c3830e70c3813041e430e0c139e0c3830e430e0c39c30e0c390c827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
