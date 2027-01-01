import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2273 : run (boxR T) 60 720896 1966080 65536 131072 98304 106496 0xe09041c10021087878780701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2274 : run (boxR T) 60 917504 1703936 131072 131072 98304 106496 0x21070841e040e1c10c3879038093024e703841c30e107810c1387041304e1e430e024c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2275 : run (boxR T) 60 917504 1966080 131072 131072 98304 106496 0x32009027241c901c078327082407041e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
