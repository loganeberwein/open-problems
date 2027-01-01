import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p196 : run (boxS T true false) 60 1769472 2621440 589824 524288 40960 49152 0x13040e09e0824209c209027b0c3830e43209c320c90380e780e0390c380e70c3830e4321ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p197 : run (boxS T true false) 60 3538944 2621440 1179648 524288 40960 49152 0x130e0c39070c3830e41e04c3b0c38241c2107830ee04c13830ec1304e0c0827ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
