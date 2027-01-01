import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4409 : run (boxR T) 60 2031616 1179648 65536 131072 327680 335872 0x2090270824209e0c810270e430e0241c079c20908327902409c210878204c390830e700e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4410 : run (boxR T) 60 1900544 1441792 65536 131072 327680 335872 0x30e0c908270421e08241c1079041c2107830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4411 : run (boxR T) 60 2031616 1441792 65536 131072 327680 335872 0x9070c138130e421e082420c9c32090790409c21087820c90c830e70409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
