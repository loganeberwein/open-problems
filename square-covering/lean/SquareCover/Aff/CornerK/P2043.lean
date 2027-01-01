import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5394 : run (boxR T) 60 655360 1179648 131072 131072 425984 434176 0xe0209390827013830e4c1070e0c3903830e780e090270c8324209e40e00939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5395 : run (boxR T) 60 589824 1441792 65536 131072 425984 434176 0x2108270421e04209c10790c832410701e0c39c2090c82782090c83270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
