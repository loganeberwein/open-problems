import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p167 : run (boxS T true false) 60 2949120 1572864 589824 524288 49152 57344 0x30e039e0082780209e430e0c390c83270824e0824320c9c2139c30e0c3907b0c824320c9c209380380e7082430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p168 : run (boxS T true false) 60 4128768 1572864 589824 524288 49152 57344 0x3201c07b0070008270e039e00380e79ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p169 : run (boxS T true false) 60 1179648 1572864 1179648 524288 57344 65536 0x8270380e40e09e0c38241c07b0c3830e4c80701ee080701ec30e01c087ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
