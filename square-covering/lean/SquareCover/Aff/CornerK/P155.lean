import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p415 : run (boxS T true false) 60 9289728 917504 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p416 : run (boxS T true false) 60 5013504 524288 294912 524288 16384 24576 0x10701e040c39c1030e780c3830e7030e0c39e4c1030e7040c39e030e0c39c0c3830e793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p417 : run (boxS T true false) 60 5603328 524288 294912 524288 16384 24576 0x107041e040c39c1030e780c3830e7030e0c39e4c1030e7040c39e030e0c39c0c3830e793b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
