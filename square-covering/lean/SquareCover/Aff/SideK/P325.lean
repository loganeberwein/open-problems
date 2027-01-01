import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p925 : run (boxS T true true) 60 1179648 5898240 1179648 1179648 49152 57344 0x20c3b0830ee01c078107041ec107041e041c107bb03830ec30e0c3b8107041e041c107b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p926 : run (boxS T true true) 60 1179648 8257536 1179648 1179648 49152 57344 0x107041e04c13b041c10781304ee0c38c30e3b041c10781304ec107041e04c13b830e30c38ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
