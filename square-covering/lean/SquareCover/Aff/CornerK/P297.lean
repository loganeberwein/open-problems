import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p813 : run (boxS T true false) 60 7962624 2621440 294912 524288 24576 32768 0x320c90c8327080e42039e0c8324320c9c203900e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p814 : run (boxS T true false) 60 8552448 2621440 294912 524288 24576 32768 0x10702409e041c1079041c09078107041e70c3830e430e0c39e041c1078107041e4107041e041c1079c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p815 : run (boxS T true false) 60 9142272 2359296 294912 262144 24576 32768 0x30e041c10790c38107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
