import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p594 : run (boxS T true false) 60 5308416 1572864 589824 524288 24576 32768 0x10704e0c3b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p595 : run (boxS T true false) 60 6488064 1572864 589824 524288 24576 32768 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c3907b0c3830e430e0c39c30e0c3907810704ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
