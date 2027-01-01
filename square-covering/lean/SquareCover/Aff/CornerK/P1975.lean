import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5217 : run (boxR T) 60 1507328 720896 65536 65536 409600 417792 0x20901c80872704209e04209c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5218 : run (boxR T) 60 1441792 917504 131072 131072 409600 417792 0x320c9041c107810701e70824070e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5219 : run (boxR T) 60 1703936 131072 131072 131072 409600 417792 0x1304e0c390c82704c13830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5220 : run (boxR T) 60 1638400 393216 65536 131072 409600 417792 0x2090c3830e7082430e0c39e0c3830e430e0c39c30e0c390c3830e790c3830e430e09c30e0c390c3827821070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
