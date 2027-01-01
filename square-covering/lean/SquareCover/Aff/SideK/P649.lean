import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1868 : run (boxS T true true) 60 8847360 8847360 589824 589824 40960 49152 0x107041e0c3830e41c30e0c3907b0824209c107830e0c390270c3830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1869 : run (boxS T true true) 60 5898240 5898240 1179648 1179648 49152 57344 0x320c3b0830ee01c078107041ec107041e041c107bb0830ec30e0c3b8107041e041c107b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
