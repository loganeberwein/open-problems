import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1795 : run (boxS T true true) 60 5603328 8847360 294912 589824 32768 40960 0x30e041c1079041c1078107041e70c38107041e4107041e041c1079e041c1078107041e40c39c107041e041c1079030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1796 : run (boxS T true true) 60 6488064 7667712 589824 589824 32768 40960 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
