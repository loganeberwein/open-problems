import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1289 : run (boxS T true true) 60 6193152 294912 294912 294912 24576 32768 0x1304e04c139030e0c39c0c3830e780c3830e7030e0c39e704c1381304e40c3830e7030e0c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1290 : run (boxS T true true) 60 6193152 884736 294912 294912 24576 32768 0x10c3870430e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1291 : run (boxS T true true) 60 6782976 294912 294912 294912 24576 32768 0x4c13904c1030e7810c3830e70430e0c39e701381304e410c3830e70430e0c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
