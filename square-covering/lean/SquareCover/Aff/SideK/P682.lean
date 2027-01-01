import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1966 : run (boxR T) 60 1212416 688128 32768 32768 69632 73728 0x90072720c09027901072404c9c810c107827024209e7041e0840701e0c39c0902721024209c830421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1967 : run (boxR T) 60 1212416 753664 32768 32768 69632 73728 0x2101c870e01c2101c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1968 : run (boxR T) 60 1277952 720896 32768 65536 69632 73728 0x701e0c390c38241304e0c39c301e0c39084c02409e1078107041e78101c07830e70840701e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
