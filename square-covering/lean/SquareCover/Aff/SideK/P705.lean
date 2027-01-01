import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2034 : run (boxR T) 60 393216 655360 131072 131072 73728 81920 0x82420c9e02090c380e79007842039c07201c908327803830e7041c138107041e413204c139e708130e40701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2035 : run (boxR T) 60 393216 917504 131072 131072 73728 81920 0x209e10209082780824209e7024209c8209082724132082409c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
