import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5363 : run (boxR T) 60 1638400 65536 65536 65536 430080 434176 0x701e041c10790421c108782130841e701c078107041e409087024209e0841c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5364 : run (boxR T) 60 1638400 196608 65536 65536 425984 434176 0x2090c3830e7082430e0c39e0c3830e4301e01c079c30e0c3901c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
