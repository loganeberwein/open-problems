import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p766 : run (boxS T true true) 60 1769472 3538944 589824 1179648 40960 49152 0x107041e041c107b041c1078107041ee0c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p767 : run (boxS T true true) 60 2949120 1179648 589824 1179648 40960 49152 0x23201c3809304ec320cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p768 : run (boxS T true true) 60 4128768 1179648 589824 1179648 40960 49152 0x23082e030e0c39c0c3830e78101c0780270209e704027009e020c39c0830e79ec0c3830e7030e0c39e041c1027bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
