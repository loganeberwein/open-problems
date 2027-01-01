import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5346 : run (boxR T) 60 1245184 65536 65536 65536 425984 434176 0x701e01c0790421c108781304e70c380701e410870421e04c139e041c107830e430e09c1070e0c390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5347 : run (boxR T) 60 1245184 196608 65536 65536 425984 434176 0x2090c3830e7082430e0c39e0830e430e01c079c20c90c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
