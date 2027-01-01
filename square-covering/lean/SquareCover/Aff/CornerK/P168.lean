import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p447 : run (boxS T true false) 60 8847360 524288 589824 524288 40960 49152 0x30e0c39030e70c3830e40c39e30c3830e40c39c20c9030e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p448 : run (boxS T true false) 60 5308416 524288 589824 524288 49152 57344 0x1304e01c079304c1380701e4e304c13802700c39e4c1304e00c39c030e7938e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p449 : run (boxS T true false) 60 6488064 524288 589824 524288 49152 57344 0x30e021c0c87930c84e0c3830e41c079304c1380701e4e304c1380701e4c1304e01c07938e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
