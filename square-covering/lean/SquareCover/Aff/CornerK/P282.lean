import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p771 : run (boxS T true false) 60 5013504 2621440 294912 524288 8192 16384 0x20c390c83270c8324e0c3830e4320c9c321390c830e70c830e40c9e03241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p772 : run (boxS T true false) 60 5603328 2359296 294912 262144 8192 16384 0x20c39080e70830e4e0c3830e430e0c39c30e0c9390c830e70c830e40c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
