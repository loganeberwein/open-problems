import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2186 : run (boxR T) 60 131072 1310720 131072 262144 90112 98304 0x30e0c1390c0780701e70c381304e4107041e01c079e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2187 : run (boxR T) 60 393216 1310720 131072 262144 90112 98304 0x204c390c3830e7041c8201390870324e41070e041c079e03209c320c90327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2188 : run (boxR T) 60 131072 1835008 131072 262144 90112 98304 0x320c90c82720c824209c904c80932704209e082430e039c301e03901c210780c3870430e1e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
