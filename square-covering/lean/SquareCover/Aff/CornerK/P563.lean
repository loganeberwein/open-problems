import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1507 : run (boxS T true true) 60 6782976 4128768 294912 589824 8192 16384 0x30e01c07901c078107041e70c380701e40701e041c1079e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1508 : run (boxS T true true) 60 7372800 294912 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1509 : run (boxS T true true) 60 7372800 884736 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
