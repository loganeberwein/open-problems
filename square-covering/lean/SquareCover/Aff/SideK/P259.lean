import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p753 : run (boxS T true true) 60 884736 4128768 294912 589824 32768 40960 0x9030e70240c39e0c38107041e41c30e041c107907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p754 : run (boxS T true true) 60 1769472 3538944 589824 1179648 32768 40960 0x1030e7040c39e0c3830e41c30e0c3907b040c39c09030e7830e0c39070c3830e41ee0c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p755 : run (boxS T true true) 60 2949120 1179648 589824 1179648 32768 40960 0x3201c82130ec0cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p756 : run (boxS T true true) 60 3833856 589824 294912 589824 32768 40960 0x10c3870430e1e04c1381304e4201c079c130e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
