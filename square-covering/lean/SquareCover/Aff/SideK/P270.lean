import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p785 : run (boxS T true true) 60 884736 5013504 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p786 : run (boxS T true true) 60 884736 5603328 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p787 : run (boxS T true true) 60 294912 6193152 294912 294912 16384 24576 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
