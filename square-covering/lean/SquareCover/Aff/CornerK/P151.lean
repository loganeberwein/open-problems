import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p405 : run (boxS T true false) 60 8699904 262144 147456 262144 8192 16384 0xe0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e790c3830e4c30e0c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p406 : run (boxS T true false) 60 8404992 655360 147456 131072 8192 16384 0x320c390c830e70830e420c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
