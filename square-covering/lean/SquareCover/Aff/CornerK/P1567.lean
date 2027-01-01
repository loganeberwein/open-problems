import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4159 : run (boxR T) 60 196608 1441792 65536 131072 311296 319488 0x1070240e039e08241c20903830e7904209c0e0c390832780e03903830e70c3830e4321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4160 : run (boxR T) 60 393216 1179648 131072 131072 311296 319488 0x130e04c13904209c1082781082704209e701c20908278108270824209e42090380e708241e082420c9c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
