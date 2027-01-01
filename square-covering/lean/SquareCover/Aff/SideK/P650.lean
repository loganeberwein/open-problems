import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1870 : run (boxS T true true) 60 5308416 8257536 589824 1179648 49152 57344 0x107041e0c381304e41c30e04c13907b041c107830e04c139070c381304e41ee0c38c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1871 : run (boxS T true true) 60 6488064 7667712 589824 589824 49152 57344 0x1321070e041cb0c38e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1872 : run (boxS T true true) 60 6193152 8847360 294912 589824 49152 57344 0x107041e0c381304e41c30e04c13907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1873 : run (boxS T true true) 60 6782976 8552448 294912 294912 49152 57344 0x32041c90832704e04c1390841c8704c1381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
