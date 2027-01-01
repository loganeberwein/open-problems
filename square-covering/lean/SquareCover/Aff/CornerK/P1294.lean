import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3469 : run (boxR T) 60 131072 1179648 131072 131072 262144 270336 0x1070409e0409c1082790421c210878107041e70824209c1087808701e42090708241e08241c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3470 : run (boxR T) 60 131072 1441792 131072 131072 262144 270336 0x20930e084c90c8270824209e0c8324209c2090790824209c107820907041e7041c1078107041e410704e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
