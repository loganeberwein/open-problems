import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5115 : run (boxR T) 60 1441792 1310720 131072 262144 393216 401408 0x30e009c07904c3810704e70c813024e4320c39e03830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5116 : run (boxR T) 60 1179648 1835008 131072 262144 393216 401408 0x209007801e7021c0e1083278300e039e4209070824e084209c2090279e0c3830e4320c9c0e0c39080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
