import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5322 : run (boxR T) 60 196608 131072 65536 131072 425984 434176 0x10704209e024039c20c390383041e79080e40701e0c39c20c3901c07830e782108270380e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5323 : run (boxR T) 60 65536 393216 65536 131072 425984 434176 0x20908270c3832430e0c39e084209c21082790824209c3041e0c390c107830e7820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
