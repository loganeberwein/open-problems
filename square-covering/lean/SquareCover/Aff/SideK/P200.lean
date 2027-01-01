import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p583 : run (boxS T true false) 60 6635520 3407872 147456 262144 16384 24576 0x107030e4039e0c3830e430e0c39c30e0c1390c3830e79041c107830e0c3903830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p584 : run (boxS T true false) 60 6930432 3407872 147456 262144 16384 24576 0x107041e0830e40c39c30e0c3903830e79041c10780c39030e70830e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
