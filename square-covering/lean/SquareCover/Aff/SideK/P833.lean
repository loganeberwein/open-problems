import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2406 : run (boxR T) 60 1703936 917504 131072 131072 131072 139264 0x210301e1c827041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2407 : run (boxR T) 60 1966080 655360 131072 131072 131072 139264 0x939302039380e0c13930c09078090270840e1e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2408 : run (boxR T) 60 1966080 917504 131072 131072 131072 139264 0x90241c210278080e700e0c39e708041e40830e7030e0c079e030e1c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
