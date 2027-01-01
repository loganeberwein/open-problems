import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2679 : run (boxR T) 60 262144 262144 262144 262144 401408 409600 0x30e0c390c83270c83240e1e038407041e0209c079c30e0c390c80727b08430e0c9c0824e04c2102790c8278320c932e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2680 : run (boxR T) 60 131072 655360 131072 131072 401408 409600 0x90c3830e70824320c9e08430e0c39c210790824c13813041e7084c842108270209e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
