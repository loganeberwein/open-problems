import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1345 : run (boxS T true true) 60 3833856 9142272 294912 294912 40960 49152 0x10001079e7083240720c9c820908272410720c9041c82720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1346 : run (boxS T true true) 60 4423680 8847360 294912 589824 40960 49152 0x107041e0c3830e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1347 : run (boxS T true true) 60 1179648 5898240 1179648 1179648 49152 57344 0xe030ec0c3bb01078041ec107041e041c107b80e0c3b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
