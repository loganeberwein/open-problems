import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2126 : run (boxR T) 60 1179648 786432 131072 262144 81920 90112 0x2090c38301e701c1078041e4108704e041c2108279e04c1383041e42039c209070e041c0902790c8304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2127 : run (boxR T) 60 1376256 655360 65536 131072 81920 90112 0x130e03241c82130324e084c0e1390827001c90327240c9e4320c139c0907908090270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2128 : run (boxR T) 60 1507328 589824 65536 65536 81920 90112 0x3032409e0c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
