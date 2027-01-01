import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1717 : run (boxS T true true) 60 6782976 9142272 294912 294912 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1718 : run (boxS T true true) 60 7372800 5308416 294912 589824 24576 32768 0x41c10790107041e70107041e4041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
