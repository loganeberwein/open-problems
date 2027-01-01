import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p776 : run (boxS T true true) 60 4128768 3538944 589824 1179648 49152 57344 0x10701078041e4041e00908279e04c04e01390827b041c10781304ee01382c0e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p777 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 57344 65536 0xc3b02382e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p778 : run (boxS T true true) 60 589824 3538944 589824 1179648 57344 65536 0x107041e041c107b041c1007801e781070107802409e40241e0209079ee0c38c30380e41e03bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p779 : run (boxS T true true) 60 1769472 3538944 589824 1179648 57344 65536 0x107041e041c107b041c1078107041ee0c23b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
