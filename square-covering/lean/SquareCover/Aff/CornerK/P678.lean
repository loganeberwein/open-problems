import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1807 : run (boxS T true true) 60 8847360 5308416 589824 589824 32768 40960 0x10870421e01c07824107041e01c39c0701e09041c107830e7b08421c107832039041c0783041e7040c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1808 : run (boxS T true true) 60 8847360 6488064 589824 589824 32768 40960 0x107041e041c107b08421c107821087041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1809 : run (boxS T true true) 60 7667712 7667712 589824 589824 32768 40960 0x107041e041c107b03832409c107809027041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
