import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5251 : run (boxR T) 60 65536 131072 65536 131072 417792 425984 0x30e0c390c3827082421e0841c210790841c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5252 : run (boxR T) 60 196608 131072 65536 131072 417792 425984 0x30e0c079080e701c3830e41304e09e0c382421c2107904209c2108782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5253 : run (boxR T) 60 65536 393216 65536 131072 417792 425984 0x20907041e08241c10790824209c10827820908327024209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
