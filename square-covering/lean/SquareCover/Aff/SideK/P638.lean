import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1831 : run (boxS T true true) 60 7962624 8847360 294912 589824 32768 40960 0x107041e0c38241c30e107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1832 : run (boxS T true true) 60 8847360 7667712 589824 589824 32768 40960 0x107041e04209c10827b08421c1078210801e7041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1833 : run (boxS T true true) 60 8847360 8847360 589824 589824 32768 40960 0x900701e702401c079e0c38107041e41c30e041c107907b0801e4201c1079c107830e041c102790870c3841ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
