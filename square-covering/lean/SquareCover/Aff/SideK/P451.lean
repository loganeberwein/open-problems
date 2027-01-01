import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1306 : run (boxS T true true) 60 7667712 2949120 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1307 : run (boxS T true true) 60 7372800 4128768 294912 589824 24576 32768 0x107041e041c107904c1381304e7041c1078107041e41304e04c139e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1308 : run (boxS T true true) 60 7962624 3833856 294912 294912 24576 32768 0x20390704c81324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1309 : run (boxS T true true) 60 7815168 4423680 147456 294912 24576 32768 0x2010790804e7041e041c8107241072041c9c107901382409c138107204c908704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
