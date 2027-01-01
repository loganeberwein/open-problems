import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1834 : run (boxS T true true) 60 5308416 5898240 589824 1179648 40960 49152 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1835 : run (boxS T true true) 60 6488064 5898240 589824 1179648 40960 49152 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1836 : run (boxS T true true) 60 5308416 7667712 589824 589824 40960 49152 0x30e01c07b0c380701ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
