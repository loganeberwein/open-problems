import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p111 : run (boxS T true false) 60 3833856 786432 294912 262144 8192 16384 0x1030e70087840c830e7082420c9e030e039c30e0c390c830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p112 : run (boxS T true false) 60 4276224 262144 147456 262144 8192 16384 0x70e0c390c3830e4c304e0c393830e0c3930c00e78300e0079e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p113 : run (boxS T true false) 60 4571136 262144 147456 262144 8192 16384 0x701e0c390c3830e4c30e0c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p114 : run (boxS T true false) 60 4423680 786432 294912 262144 8192 16384 0x1030e7040c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
