import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5234 : run (boxR T) 60 393216 1179648 131072 131072 409600 417792 0x3041e041c2108790c138107041e7041c2138070e410704209e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5235 : run (boxR T) 60 393216 1441792 131072 131072 409600 417792 0x20902703242039e0c380e41c30e0c390c382790c203938107041e7040c9c3809082701e40e0c9082702421e0824c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
