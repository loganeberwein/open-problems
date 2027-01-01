import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1430 : run (boxS T true true) 60 7815168 4276224 147456 147456 0 8192 0x320c39030e7030e409e0c38107041e41304e030e40c39c0c39030e79c30e041c10790c380c39030e7030e40c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1431 : run (boxS T true true) 60 7815168 4571136 147456 147456 0 8192 0x324041c1079c100701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1432 : run (boxS T true true) 60 8110080 4276224 147456 147456 0 4096 0x30e041c107904c1380c39030e7030e40c39e70c38107041e41304e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
