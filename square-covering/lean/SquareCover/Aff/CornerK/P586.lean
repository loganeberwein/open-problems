import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1574 : run (boxS T true true) 60 9289728 4423680 147456 294912 16384 24576 0x701e041c10790c3830e41c30e0c3907830e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1575 : run (boxS T true true) 60 5308416 589824 589824 589824 24576 32768 0x10c38270430e1e0c381304e430e0c39c30e0c390c3830e7b04321c107830e0c390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1576 : run (boxS T true true) 60 5308416 1769472 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
