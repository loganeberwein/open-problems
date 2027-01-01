import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2161 : run (boxR T) 60 983040 1376256 65536 65536 81920 90112 0x241c902704e0380e409c01c907808708041e41320c079e4204c20139079c20c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2162 : run (boxR T) 60 983040 1507328 65536 65536 81920 86016 0x870824320079e02108790824301e09c107209010727803824041e039e7020902724007241c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
