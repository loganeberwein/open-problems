import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5481 : run (boxR T) 60 720896 1507328 65536 65536 434176 442368 0x107041e041c079013804e701c38324107041e041c079e041c078070e413041e041c1079c3209041c078070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5482 : run (boxR T) 60 917504 1310720 131072 262144 434176 442368 0xe0390827041c04e01390278201390704c1078107041e420139e4304e0139e041c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
