import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3317 : run (boxR T) 60 196608 1769472 65536 65536 245760 253952 0x1e0107901c1078107041e7041c0781072407041e01079e00780e40704e0c139c13204c9010780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3318 : run (boxR T) 60 65536 1900544 65536 65536 245760 253952 0x10701e041c901c1078041e7041c13810704e41320c9e04c81324041e0079c10704e01c3904c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
