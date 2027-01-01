import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5353 : run (boxR T) 60 1507328 65536 65536 65536 430080 434176 0x701e041c1079024209c090827821070841e701c078107041e4090870421e0841c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5354 : run (boxR T) 60 1507328 196608 65536 65536 425984 434176 0x2090c3830e7082430e0c39e0c3830e40701e01c079c30e0c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
