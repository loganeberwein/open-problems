import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p850 : run (boxS T true true) 60 3686400 9142272 147456 294912 16384 24576 0x824209e038107041e401e041c1079c210c8790039c20908278041e041c107901078107041e701c8410721e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p851 : run (boxS T true true) 60 3981312 8994816 147456 147456 16384 20480 0x810724072041c9e01072041c9041c810727901072041c9041c8107278041c8107241072041c9e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
