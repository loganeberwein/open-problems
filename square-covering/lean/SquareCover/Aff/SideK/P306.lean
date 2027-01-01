import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p877 : run (boxS T true true) 60 3833856 6782976 294912 294912 24576 32768 0x209082720824209c90824209c8209082727009082780824209e40824209e02409c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p878 : run (boxS T true true) 60 4423680 6488064 294912 589824 24576 32768 0x107041e0240c39c09030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p879 : run (boxS T true true) 60 2949120 7667712 589824 589824 24576 32768 0x1072041c9041c821327041e041c840902721c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p880 : run (boxS T true true) 60 2654208 8847360 294912 589824 24576 32768 0x107041e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
