import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1627 : run (boxS T true true) 60 8847360 589824 589824 589824 40960 49152 0x30e0c39070c3830e41e041c107810701e41c107041e01c07907b0c3830e41c20390780701e01c079070c83241ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1628 : run (boxS T true true) 60 8847360 1769472 589824 589824 40960 49152 0x107041e0430e1c10c387b041c107810c387041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1629 : run (boxS T true true) 60 7667712 2949120 589824 589824 40960 49152 0x1070241e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
