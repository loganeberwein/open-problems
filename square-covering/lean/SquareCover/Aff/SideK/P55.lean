import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p164 : run (boxS T true false) 60 4608000 3768320 36864 32768 16384 18432 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p165 : run (boxS T true false) 60 4681728 3735552 36864 65536 16384 18432 0x1070830e4039e03830e420c39c30e0c390c3830e79041c0907803902703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
