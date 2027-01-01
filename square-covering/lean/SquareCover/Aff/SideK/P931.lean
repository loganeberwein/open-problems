import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2688 : run (boxR T) 60 262144 262144 262144 262144 409600 417792 0xe0c390c3830e70c13832430e039e01c0780e41082704e04209c1079c30e0c393b082430e0c39c200939382e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2689 : run (boxR T) 60 65536 655360 65536 131072 409600 417792 0x2090c8270c84e0824209c90824c2090382782090270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2690 : run (boxR T) 60 196608 655360 65536 131072 409600 417792 0x1070380e40e0c39e040e039c32090c3832790824209c21382093024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
