import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1167 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 32768 40960 0x30e041c3b0832e041c1078107041ec30e041c13bb0c107041e0c107b8204c13b03830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1168 : run (boxS T true true) 60 1179648 3538944 1179648 1179648 32768 40960 0x30e04c13b0c381304ee0832c3b0c381304ec107042039e041c0e0390827b820b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
