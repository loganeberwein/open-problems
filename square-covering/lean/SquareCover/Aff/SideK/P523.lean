import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1516 : run (boxS T true true) 60 8257536 1179648 1179648 1179648 57344 65536 0x2041c107b081070ee0c10781303830e41ec072024c13bb030ec0c3b8204c13b0093024eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1517 : run (boxS T true true) 60 7667712 3538944 589824 1179648 57344 65536 0x304e0b0241c210878132e0c23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1518 : run (boxS T true true) 60 8847360 2949120 589824 589824 57344 65536 0x13041e03b04c82e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1519 : run (boxS T true true) 60 8552448 4128768 294912 589824 57344 65536 0x3204c90704e04c81070e40c9c13904c810727041e03241c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1520 : run (boxS T true true) 60 9142272 3833856 294912 294912 57344 65536 0x30e0c1390704c1381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
