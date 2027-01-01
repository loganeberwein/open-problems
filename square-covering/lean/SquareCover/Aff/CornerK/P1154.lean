import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3086 : run (boxR T) 60 393216 1441792 131072 131072 212992 221184 0x304209e0c1079041c21381070241e704c3820907041e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3087 : run (boxR T) 60 131072 1835008 131072 262144 212992 221184 0x70824209e041c1079041c107810870e7041c3832430e0c9e041c10781070e43041e041c39c3041e03901c1087830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
