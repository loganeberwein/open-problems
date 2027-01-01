import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1555 : run (boxS T true true) 60 7372800 1769472 294912 589824 16384 24576 0x20c390c38070e70832420c39e0c38107041e4107041e041c1079c30e01c3901c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1556 : run (boxS T true true) 60 7962624 1474560 294912 294912 16384 24576 0x107041e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1557 : run (boxS T true true) 60 7962624 2064384 294912 294912 16384 24576 0x30e041c0790c38107041e70c8070e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
