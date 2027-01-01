import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3821 : run (boxR T) 60 1245184 1441792 65536 131072 286720 294912 0x10827041e080e42039c1079082430e01c39c210830e783203901c3830e70240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3822 : run (boxR T) 60 1441792 1179648 131072 131072 286720 294912 0x107041e08409c209079041c10878304e7082421c320c13908278210270c380e4209e42108270824209e041c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
