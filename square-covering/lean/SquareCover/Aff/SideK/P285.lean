import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p825 : run (boxS T true true) 60 3686400 6045696 147456 147456 16384 24576 0x41e041c1079041c107810704e7041e041c8132410721c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p826 : run (boxS T true true) 60 3686400 6340608 147456 147456 16384 24576 0xe041c107901078107041e7041e041c8107241072041c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p827 : run (boxS T true true) 60 3981312 6045696 147456 147456 16384 24576 0x1072041c9041c810727041e041c82132410721c041e0090279010780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
