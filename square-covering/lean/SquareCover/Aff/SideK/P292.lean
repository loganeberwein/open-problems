import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p842 : run (boxS T true true) 60 3981312 7962624 147456 294912 16384 24576 0x20908272041c107810704e4107041e041c9c10790832420c39c8107041e041c9041c810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p843 : run (boxS T true true) 60 4423680 7667712 294912 589824 16384 24576 0x41c107908107041e70107041e42041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
