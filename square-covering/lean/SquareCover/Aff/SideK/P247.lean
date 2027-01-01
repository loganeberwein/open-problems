import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p713 : run (boxS T true true) 60 4128768 2949120 589824 589824 16384 24576 0x90702409e041c09027b080e4039c107809027041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p714 : run (boxS T true true) 60 3833856 3833856 294912 294912 16384 24576 0x13013804e4209e04c070241e08241c210790827901383041e704c8421c1381304e41321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p715 : run (boxS T true true) 60 3686400 4423680 147456 294912 16384 24576 0x10272082421c9024209c82108727041e041c10790824209c82108724209082721c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
