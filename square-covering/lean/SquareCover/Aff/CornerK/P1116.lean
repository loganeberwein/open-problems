import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2991 : run (boxR T) 60 589824 655360 65536 131072 196608 204800 0x209027080e4209e03830e42039c30e0c390c3832790241c2090278203908270381070e4302409e041c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2992 : run (boxR T) 60 720896 655360 65536 131072 196608 204800 0x10708241e0824209c20c9082790241c107832009c90c870241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
