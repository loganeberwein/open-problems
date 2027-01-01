import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1305 : run (boxS T true true) 60 3833856 5308416 294912 589824 16384 24576 0x1072010790041e7041c8107241072041c9e0078041e4041e01079c1072041c9041c87b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1306 : run (boxS T true true) 60 4423680 5308416 294912 589824 16384 24576 0x10701078041e4041e01079e041c041e0107901078041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
