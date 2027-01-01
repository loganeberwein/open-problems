import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p973 : run (boxS T true true) 60 6930432 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c0790700701e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p974 : run (boxS T true true) 60 7225344 294912 147456 294912 16384 24576 0x13041e0430e0c39c10c3830e790c8430e0c39c0c3830e7810c381304e7041304e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p975 : run (boxS T true true) 60 7520256 294912 147456 294912 16384 24576 0x1304e0420c39c10c3830e790c3832430e0c39c30e10c3830e7810c381304e70430e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
