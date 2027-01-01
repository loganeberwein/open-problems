import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p89 : run (boxS T true false) 60 2359296 1572864 2359296 524288 32768 40960 0x230e00387803209c13808270e70c3830e4320c9ec209082701e0824209c0827ba0c3832c323830ea (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p90 : run (boxS T true false) 60 1179648 1572864 1179648 524288 40960 49152 0x320cb08e0c3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p91 : run (boxS T true false) 60 3538944 1572864 1179648 524288 40960 49152 0x320c3b03000e1e1ee00380e7801e00790824320c9c10780c8327041e70c3830e40c9ec20908270e0209c0827ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
