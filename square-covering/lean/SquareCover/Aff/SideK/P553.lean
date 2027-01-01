import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1600 : run (boxS T true true) 60 8404992 5603328 147456 294912 16384 24576 0x1c901072701e041c80902724107202409c9c1079010724072041c9c107810720824209c39041c82090827041e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1601 : run (boxS T true true) 60 8699904 5455872 147456 147456 16384 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
