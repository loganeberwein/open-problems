import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p840 : run (boxS T true true) 60 3981312 7372800 147456 294912 16384 24576 0x20c390807270e041c8107241072041c9c1001e7908107242041c9c381072041c9041c8107270041e401079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p841 : run (boxS T true true) 60 3686400 7962624 147456 294912 16384 24576 0x90270824209e0c810704e4070e041c9c1079024209c20908278107041e041c9041c107810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
