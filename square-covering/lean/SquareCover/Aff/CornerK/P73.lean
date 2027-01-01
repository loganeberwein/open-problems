import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p198 : run (boxS T true false) 60 589824 2621440 589824 524288 49152 57344 0x9e007901c210783041e703824209c30e0c390c8782090870824e4209321e0c8324c3b04c13832e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p199 : run (boxS T true false) 60 1769472 2621440 589824 524288 49152 57344 0x13038430e0c39e0824209c32093b0c3830e4320c9c0c900e780c3830e70c3830e4320c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
