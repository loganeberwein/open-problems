import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2227 : run (boxR T) 60 655360 786432 131072 262144 98304 106496 0x1c9021c078102701e704070e0c9e003930824e41c0930824e084c1079080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2228 : run (boxR T) 60 917504 655360 131072 131072 98304 106496 0x10107870824209c093810870824209e4107208241c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2229 : run (boxR T) 60 917504 917504 131072 131072 98304 106496 0x104c100e780c827021e701c07801e42103830e7084320c9e01c10c8279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
