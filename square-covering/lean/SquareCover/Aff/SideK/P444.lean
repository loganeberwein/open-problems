import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1283 : run (boxS T true true) 60 4866048 294912 147456 294912 24576 32768 0x1304e04039c1030e79030e0c39c0c3830e780c380701e7030e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1284 : run (boxS T true true) 60 5160960 294912 147456 294912 24576 32768 0x1304e0409c10279030e0c39c0c3830e780c380701e7030e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1285 : run (boxS T true true) 60 5013504 884736 294912 294912 24576 32768 0x10c87041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
