import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5299 : run (boxR T) 60 1966080 655360 131072 131072 417792 425984 0xe0c390c38301e70c1383041e430e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5300 : run (boxR T) 60 1966080 917504 131072 131072 417792 425984 0x304e0c10790c3830e700e41c30e0c3900e7830e0c39070c3830e40e0c39e413041e041c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5301 : run (boxR T) 60 131072 1179648 131072 131072 417792 425984 0x1070841e041c079041c108781027041e7041c3830e41070e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
