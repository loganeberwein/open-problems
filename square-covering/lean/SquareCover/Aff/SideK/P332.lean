import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p945 : run (boxS T true true) 60 5160960 147456 147456 147456 16384 24576 0x1c0780701e7040701e01c079e030e40701e020c39c0c3830e79c0c3901c02780c3830e7030e0c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p946 : run (boxS T true true) 60 5160960 442368 147456 147456 16384 24576 0x10c3830e7030e0c39e030e0c39c0c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p947 : run (boxS T true true) 60 5013504 884736 294912 294912 16384 24576 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p948 : run (boxS T true true) 60 5455872 147456 147456 147456 16384 24576 0x1c0780701e700701e01c079e040701e00c39c0830e79c101c0780830e7020c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
