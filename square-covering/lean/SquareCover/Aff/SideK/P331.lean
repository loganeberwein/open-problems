import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p942 : run (boxS T true true) 60 4423680 8847360 294912 589824 57344 65536 0x107041e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p943 : run (boxS T true true) 60 4866048 147456 147456 147456 16384 24576 0x101c0780701e7040701e01c079e0304e4027009e030e0c39c0c3830e79c04c139009c030e780c3830e7030e0c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p944 : run (boxS T true true) 60 4866048 442368 147456 147456 16384 24576 0xc3830e7030e0c39e030e0c39c0c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
