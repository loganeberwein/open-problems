import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3319 : run (boxR T) 60 65536 2031616 65536 65536 245760 253952 0x1e0107901c1078107041e7041c0781072407041e01079e00780e40704e0c139c13204c90107801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3320 : run (boxR T) 60 196608 1966080 65536 131072 245760 253952 0x10704209e01c107904209c01e0107901c1078107041e7810700780e40704e0c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
