import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p396 : run (boxS T true false) 60 6782976 262144 294912 262144 8192 16384 0x701e0c390c3830e4c30e0c393830e0c3930c3830e4e701c07830e430e0c3930c3830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p397 : run (boxS T true false) 60 6782976 786432 294912 262144 8192 16384 0xc9030e7040c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p398 : run (boxS T true false) 60 7372800 262144 294912 262144 8192 16384 0x701e0c390c3830e4c30e0c393830e0c3930c3830e4e701c07830e430e0c3930c3830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
