import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p949 : run (boxS T true true) 60 5455872 442368 147456 147456 16384 24576 0x103830e70430e0c39e030e0c39c0c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p950 : run (boxS T true true) 60 5750784 294912 147456 294912 16384 24576 0x10830e70420c39e030e0c39c0c3830e7900701e01c079c01c0780701e78101c0780270039e7040701e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p951 : run (boxS T true true) 60 5603328 884736 294912 294912 16384 24576 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p952 : run (boxS T true true) 60 5308416 1769472 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
