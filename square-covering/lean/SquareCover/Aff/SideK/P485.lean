import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1402 : run (boxS T true true) 60 8552448 589824 294912 589824 32768 40960 0x30e0c390304e70420c39e0c3830e4204c139c30e0c390381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1403 : run (boxS T true true) 60 9142272 589824 294912 589824 32768 40960 0x30e0c39030e70c3830e40c39e0c3830e41c30e0c3900e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1404 : run (boxS T true true) 60 8847360 1769472 589824 589824 32768 40960 0x107041e041c107b041c81070ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
