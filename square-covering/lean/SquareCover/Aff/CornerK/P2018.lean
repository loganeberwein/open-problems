import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5329 : run (boxR T) 60 65536 589824 65536 65536 425984 434176 0x3041e0c1390c832704c383240e09e0c13832430e09c20139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5330 : run (boxR T) 60 65536 720896 65536 65536 425984 430080 0x30e0c390c07830241e701c0780701e40e0c9070c841e038241c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5331 : run (boxR T) 60 65536 720896 65536 65536 430080 434176 0xe0c0790380e7041c108278070209e410703830e421e00e41c30e0c9079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
