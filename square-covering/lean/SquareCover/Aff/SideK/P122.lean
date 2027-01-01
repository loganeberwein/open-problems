import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p369 : run (boxS T true false) 60 6782976 1572864 294912 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e0c3830e4070209e0c39c30e0c3904c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p370 : run (boxS T true false) 60 7667712 1572864 589824 524288 32768 40960 0x907080e409e041c107b0c3830e42039c30e0c390c3830e7809087080e409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p371 : run (boxS T true false) 60 8552448 1572864 294912 524288 32768 40960 0x30e0c10790c383041e703240c9e0c3830e430e0c39c09027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
