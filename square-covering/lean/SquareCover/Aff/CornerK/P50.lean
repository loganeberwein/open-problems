import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p142 : run (boxS T true false) 60 1179648 524288 1179648 524288 49152 57344 0x30e130c384e30c384c30e0938e0c3830e4c30e0c3938c30e0c3930c3830e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p143 : run (boxS T true false) 60 2949120 524288 589824 524288 49152 57344 0x30e0c930c3800c9e4e30824c2093810270e4c30e138e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p144 : run (boxS T true false) 60 3833856 524288 294912 524288 49152 57344 0x30e130e00c39c030e79300e1380320c9e4c20930e041c39380209e00827900e03930824e704c3830e40c9e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
