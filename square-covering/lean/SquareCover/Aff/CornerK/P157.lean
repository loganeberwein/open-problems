import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p420 : run (boxS T true false) 60 7372800 262144 294912 262144 16384 24576 0x1030e7040c39e030e0c39c0c3830e793040c39c1030e780c3830e7030e0c39e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p421 : run (boxS T true false) 60 7372800 786432 294912 262144 16384 24576 0x30e01c107900e039c2093810380e703824e70209c0938108270824e409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
