import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1821 : run (boxS T true true) 60 8552448 6488064 294912 589824 32768 40960 0x7201c1079041c078107041e7041e041c1078107041e4107041e041c10279c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1822 : run (boxS T true true) 60 9142272 6193152 294912 294912 32768 40960 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1823 : run (boxS T true true) 60 9142272 6782976 294912 294912 32768 40960 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
