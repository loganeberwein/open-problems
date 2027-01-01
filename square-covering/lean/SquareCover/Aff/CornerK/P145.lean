import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p390 : run (boxS T true false) 60 5013504 262144 294912 262144 8192 16384 0x701e0c390c3830e4c30e0c393830e0c3930c3830e4e701c07830e430e0c3930c3830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p391 : run (boxS T true false) 60 5013504 786432 294912 262144 8192 16384 0x1030e7040c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p392 : run (boxS T true false) 60 5603328 262144 294912 262144 8192 16384 0x701e0c390c3830e4c30e0c393830e0c3930c3830e4e701c07830e430e0c3930c3830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
