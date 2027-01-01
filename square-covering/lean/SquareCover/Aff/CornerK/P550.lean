import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1468 : run (boxS T true true) 60 8331264 4276224 73728 147456 0 4096 0x8704321e0107240409c9c1079080e41c3210783041e02409c390c138090270e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1469 : run (boxS T true true) 60 8478720 4276224 73728 147456 0 4096 0x701e04041c1079c10107041e7904c138041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1470 : run (boxS T true true) 60 8404992 4276224 147456 147456 4096 8192 0x301e0c390c3830e70c1078070209e4304e0c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
