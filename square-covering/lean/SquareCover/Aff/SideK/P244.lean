import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p702 : run (boxS T true true) 60 4276224 147456 147456 147456 16384 20480 0x4c139030e0c39c0c3830e780c3830e7030e0c39e701381304e40c3830e70320c9e030e0c39c0c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p703 : run (boxS T true true) 60 4276224 147456 147456 147456 20480 24576 0x101c07807009e7040701e009c0279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p704 : run (boxS T true true) 60 4276224 442368 147456 147456 16384 24576 0xc3830e7030e0c39e030e0c39c0c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
