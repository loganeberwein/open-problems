import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1622 : run (boxS T true true) 60 6488064 1179648 589824 1179648 40960 49152 0x107041e041c107b041c1078107041ee0830e40c39c0c9030e7809082702409ec09032702409e04209c1080e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1623 : run (boxS T true true) 60 5308416 3538944 589824 1179648 40960 49152 0x10c3830e70209e041c107b01c07810701ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
