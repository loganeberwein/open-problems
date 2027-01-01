import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5365 : run (boxR T) 60 1769472 65536 65536 65536 425984 434176 0x301e01c0790421c1087813084e701c078107041e410870421e084c2139e041c107830e430e09c107041e04c1390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5366 : run (boxR T) 60 1769472 196608 65536 65536 425984 434176 0x20903830e7082430e0c39e0830e430e01c079c0e0c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
