import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1579 : run (boxS T true true) 60 6488064 1769472 589824 589824 24576 32768 0x107041e02420c9c1027b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1580 : run (boxS T true true) 60 5308416 3538944 589824 1179648 24576 32768 0x10c3830e70430e0c39e041c107b04320c39c10278107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
