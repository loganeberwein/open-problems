import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p532 : run (boxS T true false) 60 5234688 3473408 73728 65536 16384 20480 0x3902703830e420c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p533 : run (boxS T true false) 60 5234688 3604480 73728 65536 16384 20480 0x20c39030e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p534 : run (boxS T true false) 60 5087232 3538944 73728 131072 20480 24576 0x90703830e42039e03830e40c39c30e0c390c3830e79041c107803902703830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
