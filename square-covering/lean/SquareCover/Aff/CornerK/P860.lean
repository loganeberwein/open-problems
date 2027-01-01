import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2296 : run (boxR T) 60 786432 262144 262144 262144 106496 114688 0x701e041c1079038209304e701c07832430e0c39e0c832430e009c39c0327b0430e0c39c2090c3830e782090827082409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2297 : run (boxR T) 60 655360 786432 131072 262144 106496 114688 0x104c102781082701e7040701e01c079e041c20390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2298 : run (boxR T) 60 917504 655360 131072 131072 106496 114688 0x7041e0210279041c1078041e70209072404c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
