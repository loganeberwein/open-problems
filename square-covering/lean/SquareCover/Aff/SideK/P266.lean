import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p774 : run (boxS T true true) 60 3538944 1179648 1179648 1179648 49152 57344 0xe040e0c39c10c3830e78101c0780701e7040701e01c079ec10c3830e7030e0c39e041c107bb08c8070e0cb0c8ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p775 : run (boxS T true true) 60 2949120 3538944 589824 1179648 49152 57344 0x41e01c10790107810270409e704c841e0c1078209070841e4209c213b041c10781304ee04c82c3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
