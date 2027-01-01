import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p684 : run (boxS T true false) 60 8257536 3670016 1179648 524288 49152 57344 0x30e04c139c0c381304e7b00c80930e7030e0c39ee00c3830e7030e0c39ec030e0c39c01c078107041e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p685 : run (boxS T true false) 60 5013504 3670016 294912 524288 57344 65536 0x1c079c0087030e039e79c000c3830e7030e0c39e70030e0c39c01c07830e79e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p686 : run (boxS T true false) 60 5603328 3670016 294912 524288 57344 65536 0xc39c030e79c000701e7001c079e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
