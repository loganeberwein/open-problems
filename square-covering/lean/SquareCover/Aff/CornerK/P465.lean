import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1243 : run (boxS T true true) 60 2801664 8404992 147456 147456 0 8192 0x1030e70409e00701e430e0c381304e4c30e04c13939c041c10790c3830e04c13930c381304e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1244 : run (boxS T true true) 60 2801664 8699904 147456 147456 0 8192 0x107041e030e40c39c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
