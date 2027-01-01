import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p910 : run (boxS T true true) 60 3981312 9289728 147456 147456 32768 40960 0x300421e4009e0210879e041c041e0107901078041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p911 : run (boxS T true true) 60 4423680 8847360 294912 589824 32768 40960 0x30e041c1079041c1078107041e70c38107041e4107041e041c1079e041c1078107041e409c107041e041c1079027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
