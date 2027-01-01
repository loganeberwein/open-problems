import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p813 : run (boxS T true true) 60 3244032 6782976 294912 294912 16384 24576 0x30e041c107901c078107041e70c38107041e4070e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p814 : run (boxS T true true) 60 3686400 5013504 147456 294912 16384 24576 0x107041e041c9041c138102727041e08421c8421321c1079041c8090272410720824209c9c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
