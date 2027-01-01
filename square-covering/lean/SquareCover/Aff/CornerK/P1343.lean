import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3597 : run (boxR T) 60 720896 1179648 65536 131072 270336 278528 0x301e01c0790824209c2090107801e78209070380e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3598 : run (boxR T) 60 655360 1441792 131072 131072 270336 278528 0x130e0241c1390c38130e701c108783041e4107082401e09e01c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3599 : run (boxR T) 60 851968 1179648 65536 131072 270336 278528 0x1301e02420c9c1079041c1380c90704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
