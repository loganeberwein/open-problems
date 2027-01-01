import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2270 : run (boxR T) 60 1441792 1835008 131072 262144 98304 106496 0x21021c08780e7084070e0c9e04c1384c130e093804c1387041304e09e40c139c30e1070c3841e04130e1c39009304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2271 : run (boxR T) 60 1638400 1179648 65536 131072 98304 106496 0xc90102727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2272 : run (boxR T) 60 1769472 1179648 65536 131072 98304 106496 0x10c870e0c390409c830409e4041c9081087272040e1c0908279c102782101c07830e7041c84108720c10879e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
