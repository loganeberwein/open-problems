import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5350 : run (boxR T) 60 1376256 65536 65536 65536 425984 434176 0x701e041c10790421c10878213084e701c0780701e410870421e084c2139e041c107830e430e09c107041e0c390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5351 : run (boxR T) 60 1376256 196608 65536 65536 425984 434176 0x2090c3830e7082430e0c39e0c3830e430e01c079c20c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5352 : run (boxR T) 60 1507328 65536 65536 65536 425984 430080 0x107041e04c1390c3827041c1078130e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
