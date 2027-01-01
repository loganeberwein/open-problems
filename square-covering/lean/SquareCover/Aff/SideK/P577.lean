import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1666 : run (boxS T true true) 60 9142272 6782976 294912 294912 16384 24576 0x107041e041c1079041c1078100701e70401c079e7041c1078107041e4107041e0401c079c100701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1667 : run (boxS T true true) 60 7372800 7667712 294912 589824 16384 24576 0x2041c10790c38107041e70107041e430e041c1079e0c38107041e4107041e041c1079c30e041c1079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
