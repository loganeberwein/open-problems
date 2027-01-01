import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1396 : run (boxS T true true) 60 7372800 1474560 294912 294912 0 8192 0x1070e041c1079041c1078107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1397 : run (boxS T true true) 60 7372800 2064384 294912 294912 0 8192 0x1070e041c1079041c38107041e70c8107041e432041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1398 : run (boxS T true true) 60 7962624 1474560 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
