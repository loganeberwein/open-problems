import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1563 : run (boxS T true true) 60 7815168 5603328 147456 294912 16384 24576 0x107204c9041c87041e041c1079041c8410721c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1564 : run (boxS T true true) 60 8110080 5455872 147456 147456 16384 24576 0x10708041e4201079e0824209c10702409e02409c9041c0907809027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1565 : run (boxS T true true) 60 8110080 5750784 147456 147456 16384 24576 0x1070801e4201079e0824209c041e041c901c090278107279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
