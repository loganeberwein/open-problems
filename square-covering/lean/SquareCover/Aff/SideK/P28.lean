import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p92 : run (boxS T true false) 60 1179648 1572864 1179648 524288 49152 57344 0x30e084c3b0c830ee030ec0c3ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p93 : run (boxS T true false) 60 2949120 1572864 589824 524288 49152 57344 0x30e039e00827801e4320c90c8327084e0824320c9c139c30e0c393b0c824209c380380e708430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p94 : run (boxS T true false) 60 4128768 1572864 589824 524288 49152 57344 0x3201c07b007000870e039e00380e79ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p95 : run (boxS T true false) 60 1179648 1572864 1179648 524288 57344 65536 0x30e0824c3b0c830ee030ec0c3ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
