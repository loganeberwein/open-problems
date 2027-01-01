import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2480 : run (boxR T) 60 1179648 1441792 131072 131072 155648 163840 0x3009e00c9c39c01c8780c870e700c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2481 : run (boxR T) 60 1441792 1310720 131072 262144 155648 163840 0x904c1087810870e70430039e00079c0c038780870e79e08241c204c00e4e0138130e4c30e0c93939027b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2482 : run (boxR T) 60 1310720 1835008 262144 262144 155648 163840 0x13024e03b01c13830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
