import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2171 : run (boxR T) 60 917504 1966080 131072 131072 81920 90112 0x30382420079e0210827908401e09c10720139041c8107278007824041e039e7041c8203904c8270e43201072404c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2172 : run (boxR T) 60 1179648 1179648 131072 131072 81920 90112 0x20390827013804e401e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
