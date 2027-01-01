import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3302 : run (boxR T) 60 131072 1179648 131072 131072 245760 253952 0x108701e041c079082409c2090827820908270824209e70c8324108270430e0c9e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3303 : run (boxR T) 60 131072 1441792 131072 131072 245760 253952 0x130e04c390c83270841e01c3830e4320c39c0c9079041c1380c9070e704c3830e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3304 : run (boxR T) 60 327680 1114112 65536 65536 245760 253952 0x320c90827082421e0c8130e4209c20c90279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
