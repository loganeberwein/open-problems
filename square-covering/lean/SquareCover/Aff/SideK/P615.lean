import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1771 : run (boxS T true true) 60 9142272 6193152 294912 294912 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1772 : run (boxS T true true) 60 9142272 6782976 294912 294912 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1773 : run (boxS T true true) 60 7372800 7667712 294912 589824 24576 32768 0x210721041c87041e04c841c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
