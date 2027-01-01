import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p827 : run (boxS T true false) 60 6782976 2621440 294912 524288 40960 49152 0x30e0c390c3830e70c3830e430e0c39e0c3830e40e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p828 : run (boxS T true false) 60 7667712 2621440 589824 524288 40960 49152 0x9027041e02409c107b082409c30e0c390380e78107080e409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p829 : run (boxS T true false) 60 8552448 2621440 294912 524288 40960 49152 0x30e0c390c3830e70832420c9e0c3830e430e0c39c20c908327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
