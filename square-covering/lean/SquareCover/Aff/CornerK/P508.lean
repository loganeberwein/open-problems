import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1356 : run (boxS T true true) 60 1179648 8257536 1179648 1179648 57344 65536 0x107041e04c13b041c10781304ee0c38c30e3b041c10781304ec107041e041c107b830e03b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1357 : run (boxS T true true) 60 3538944 5898240 1179648 1179648 57344 65536 0x41c81072e0830824209ec107202421cbb01078041ec1072041cb8041e01027b02ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
