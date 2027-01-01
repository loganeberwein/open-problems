import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p418 : run (boxS T true false) 60 6193152 524288 294912 524288 16384 24576 0x107041e040c39c1030e780c3830e7030e0c39e4c1030e7040c39e030e0c39c0c3830e793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p419 : run (boxS T true false) 60 6782976 524288 294912 524288 16384 24576 0x107041e040c39c1030e780c3830e7030e0c39e4c1030e7040c39e030e0c39c0c3830e793b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
