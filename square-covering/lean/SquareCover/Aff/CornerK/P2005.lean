import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5294 : run (boxR T) 60 1638400 655360 65536 131072 417792 425984 0x2039082704c107813041e42039e013813041e4209c1070841e0241c02790c13813041e790241c2090278209070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5295 : run (boxR T) 60 1769472 655360 65536 131072 417792 425984 0x10708241e08241c2090827904c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
