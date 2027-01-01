import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1523 : run (boxS T true true) 60 9142272 2064384 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1524 : run (boxS T true true) 60 7372800 2949120 294912 589824 8192 16384 0x20c390c830e702420c9e0c38070e430e041c079c20c90c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1525 : run (boxS T true true) 60 7962624 2654208 294912 294912 8192 16384 0x107041e041c1079041c1078107041e701c38107041e410701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
