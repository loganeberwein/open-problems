import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1003 : run (boxS T true true) 60 8478720 4349952 73728 73728 18432 20480 0x1072041c9041c8102727041e08421c810724210872041c079c107904c8107241c82132041c139082704e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1004 : run (boxS T true true) 60 8404992 4276224 147456 147456 20480 24576 0x32041c90704e041c801c901072724132041c9c107904c81072704e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1005 : run (boxS T true true) 60 8331264 4571136 73728 147456 16384 20480 0x900727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1006 : run (boxS T true true) 60 8441856 4497408 36864 73728 16384 18432 0x1027 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
