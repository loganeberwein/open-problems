import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p914 : run (boxS T true true) 60 1179648 8257536 1179648 1179648 40960 49152 0x107041e04c13b041c10781304ee0c3830ec30e0c3bb041c10781304ec107041e04c13b830e0c3b0c3830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p915 : run (boxS T true true) 60 2949120 5308416 589824 589824 40960 49152 0x41e041c107901078107041e7041e041c1078102704e4107041e024209c9c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
