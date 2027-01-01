import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2516 : run (boxR T) 60 655360 786432 131072 262144 180224 188416 0x101c8413209c082780827021e700721e038304e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2517 : run (boxR T) 60 917504 786432 131072 262144 180224 188416 0x27021e01c90c093809303830e4039e70420c390270c383240e0c9e0c078072430e04c9c08279e0c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2518 : run (boxR T) 60 1310720 524288 262144 524288 180224 188416 0x7080e41e0c3b0c38304e41c30e0c0279030e7830ee0832c23b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
