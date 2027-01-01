import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p80 : run (boxS T true false) 60 1179648 524288 1179648 524288 49152 57344 0x30e130c384e30c384c30e138e0c384c30e138c30e130c384e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p81 : run (boxS T true false) 60 2949120 524288 589824 524288 49152 57344 0x30e0c930c3800c9e4e30824c209380270e4c30e138e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p82 : run (boxS T true false) 60 3833856 524288 294912 524288 49152 57344 0x30e130e00c39c030e793021380320c9e4c130e041c39380209e00827900e03930824e7041c38130e40c9e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
