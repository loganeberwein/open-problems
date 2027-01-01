import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1690 : run (boxS T true true) 60 7888896 9363456 73728 73728 16384 20480 0x2007908041e7041c8132410721e010781072407041e02409c9c9 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1691 : run (boxS T true true) 60 7815168 9289728 147456 147456 20480 24576 0x1e020107908041e7901027808041e4201079e70824209c810721041c872401e0901078072721e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
