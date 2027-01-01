import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1605 : run (boxS T true true) 60 5308416 3538944 589824 1179648 32768 40960 0x10c3830e704320c39e041c107b0409c078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1606 : run (boxS T true true) 60 6488064 3538944 589824 1179648 32768 40960 0x10c3830e70430e0c39e041c107b0430e0c39c10c3830e78107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
