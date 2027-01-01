import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p558 : run (boxS T true false) 60 5455872 3276800 147456 131072 16384 20480 0x107041e041c1079041c1078107041e7041c107803907030e40c39e4107041e041c0390279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p559 : run (boxS T true false) 60 5455872 3276800 147456 131072 20480 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
