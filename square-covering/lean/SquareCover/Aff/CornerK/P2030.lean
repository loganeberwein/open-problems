import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5357 : run (boxR T) 60 1376256 589824 65536 65536 425984 434176 0x4e04c10790827041c07810701e404e04c139e04c1078107041e420139c07201c904c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5358 : run (boxR T) 60 1376256 720896 65536 65536 425984 434176 0x209041c07810701e7043209e08407201c9c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5359 : run (boxR T) 60 1507328 589824 65536 65536 425984 434176 0x209070824209e0824209c0e0c13908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
