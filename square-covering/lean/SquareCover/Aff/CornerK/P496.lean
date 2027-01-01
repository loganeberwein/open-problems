import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1324 : run (boxS T true true) 60 2949120 8257536 589824 1179648 24576 32768 0x107041e041c9041c107810727041e04209c138107243204c9c107b041c1078107041ee08324209c138210872c1304e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1325 : run (boxS T true true) 60 4128768 7667712 589824 589824 24576 32768 0x1304e0c3b04c38130e4209c0390827820908270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
