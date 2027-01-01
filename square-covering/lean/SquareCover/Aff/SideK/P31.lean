import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p101 : run (boxS T true false) 60 3538944 2621440 1179648 524288 16384 24576 0x130e04c3907041e041c107b041c09078107041ee00e41c0c3900e78107041ec0c39030e7030e40c39e00e41c0c39027ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p102 : run (boxS T true false) 60 1179648 2621440 1179648 524288 24576 32768 0x107041e041c107b041c107810704ee0241c093832c323a (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
