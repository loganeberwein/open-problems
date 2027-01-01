import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p603 : run (boxS T true false) 60 8552448 1572864 294912 524288 32768 40960 0x30e041c10790c38107041e70c3830e430e0c39e0c3813041e430e0c1079c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p604 : run (boxS T true false) 60 9142272 1572864 294912 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p605 : run (boxS T true false) 60 5308416 1572864 589824 524288 40960 49152 0x320c90704e0c3b04c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
