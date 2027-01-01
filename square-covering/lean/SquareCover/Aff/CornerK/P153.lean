import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p410 : run (boxS T true false) 60 8994816 262144 147456 262144 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e790c3830e4c30e0c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p411 : run (boxS T true false) 60 9289728 262144 147456 262144 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e790c3830e4c30e0c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
