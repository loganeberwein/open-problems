import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1636 : run (boxS T true true) 60 5308416 1179648 589824 1179648 49152 57344 0x107041e041c107b041c1078107041ee041c10781070409ec107041e0409c10827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1637 : run (boxS T true true) 60 6488064 1179648 589824 1179648 49152 57344 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1638 : run (boxS T true true) 60 5308416 3538944 589824 1179648 49152 57344 0x10c3830e70209e0c3b01c07830ee041c078107041ec30e041c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
