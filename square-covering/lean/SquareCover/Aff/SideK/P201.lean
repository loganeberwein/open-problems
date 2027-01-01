import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p585 : run (boxS T true false) 60 6635520 3932160 147456 262144 16384 24576 0x30e409c0c39030e7830e041c10790c38304e70c38107041e430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p586 : run (boxS T true false) 60 6930432 3932160 147456 262144 16384 24576 0x30e41c0c3907830e0c3903830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p587 : run (boxS T true false) 60 7372800 3407872 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c107803900e7030e40c39e4107041e041c0c3900e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
