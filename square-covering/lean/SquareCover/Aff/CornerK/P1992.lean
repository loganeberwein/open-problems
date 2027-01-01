import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5261 : run (boxR T) 60 196608 655360 65536 131072 417792 425984 0x10703830e40e039e00e41c30e0c390c3830824e790380e430e0c39c30e0c390c87830e0c390c383270c383241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5262 : run (boxR T) 60 65536 917504 65536 131072 417792 425984 0x2107041e04209c10790824209c10380e78209087082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
