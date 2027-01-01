import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p852 : run (boxS T true true) 60 3981312 8994816 147456 147456 20480 24576 0x4e401e039e0209082790041e039010780e780824209e70824209c842108721e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p853 : run (boxS T true true) 60 3981312 9289728 147456 147456 16384 20480 0x824209e01072041c9041c810727902041c908107278041c8107241072041c9e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
