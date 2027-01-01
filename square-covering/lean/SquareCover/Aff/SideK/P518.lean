import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1498 : run (boxS T true true) 60 7667712 3538944 589824 1179648 49152 57344 0x13041e013b0078324209c107809072e082c23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1499 : run (boxS T true true) 60 8847360 2949120 589824 589824 49152 57344 0x13041e0c13b041c81072e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1500 : run (boxS T true true) 60 8552448 3833856 294912 294912 49152 57344 0x132041c903270e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1501 : run (boxS T true true) 60 8404992 4423680 147456 294912 49152 57344 0x907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1502 : run (boxS T true true) 60 8699904 4276224 147456 147456 49152 57344 0x3204c90720c81324209c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1503 : run (boxS T true true) 60 8699904 4571136 147456 147456 49152 53248 0x70e01c10790c830e7041e01c10780701e43041e04c139c102790841c3810704e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
