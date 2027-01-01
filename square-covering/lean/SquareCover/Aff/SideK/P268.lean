import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p780 : run (boxS T true true) 60 3538944 1179648 1179648 1179648 57344 65536 0x204c1380c380701e70301e01c079ec100e70240c39e041c107bb0c81082701e01cb0c8ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p781 : run (boxS T true true) 60 2949120 3538944 589824 1179648 57344 65536 0x10790041e70c8107241072041c9e0138304e4209c13204c9087b041c10781304ee04c82c3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
