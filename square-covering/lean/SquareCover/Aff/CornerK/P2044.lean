import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5396 : run (boxR T) 60 720896 1441792 65536 131072 425984 434176 0x3209041c07830e70824320c9e08243209c20908279013830e4c10701e0c39013830e7830e0908270c82430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5397 : run (boxR T) 60 917504 1310720 131072 262144 425984 434176 0xe02093907013830e4c10701e0c39013830e780e0908270c8240e09e40e020939e041c210827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
