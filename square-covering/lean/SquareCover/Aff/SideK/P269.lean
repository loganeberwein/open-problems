import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p782 : run (boxS T true true) 60 4128768 3538944 589824 1179648 57344 65536 0x107038041e4041e01079e0c0e0390827b041c10781304ee01382c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p783 : run (boxS T true true) 60 294912 5013504 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p784 : run (boxS T true true) 60 294912 5603328 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
