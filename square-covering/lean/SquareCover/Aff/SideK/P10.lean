import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p37 : run (boxS T true false) 60 2654208 524288 294912 524288 16384 24576 0x10701e00c39c030e780c387030e1e4c030e700c39e030e1c0c38793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p38 : run (boxS T true false) 60 3244032 262144 294912 262144 16384 24576 0x320c9030e700c39e0c832430e1c0c3879300c39c030e780c387030e1e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p39 : run (boxS T true false) 60 3244032 786432 294912 262144 16384 24576 0x20908270e082421c390209c082781087021e70c8324321e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
