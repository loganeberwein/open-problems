import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1837 : run (boxS T true true) 60 5308416 8847360 589824 589824 40960 49152 0x9080701e704201c079e0c3810704e41c30e04c13907b04201c079c108070e7830e04c139070c381304e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1838 : run (boxS T true true) 60 6488064 7667712 589824 589824 40960 49152 0x30e01c07b0c380701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1839 : run (boxS T true true) 60 6193152 8847360 294912 589824 40960 49152 0x9080701e7024201c079e0c38107041e41c30e041c107907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
