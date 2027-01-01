import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1513 : run (boxS T true true) 60 7372800 2064384 294912 294912 8192 16384 0x10701e041c1079041c1078107041e70c38070e4070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1514 : run (boxS T true true) 60 7962624 1474560 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1515 : run (boxS T true true) 60 7962624 2064384 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
