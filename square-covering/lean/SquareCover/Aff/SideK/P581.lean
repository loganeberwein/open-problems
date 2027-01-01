import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1676 : run (boxS T true true) 60 7815168 8404992 147456 147456 16384 20480 0x241e0241c210790804e704e082409c841321c1390241c821072704c1381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1677 : run (boxS T true true) 60 7815168 8404992 147456 147456 20480 24576 0x804e41e00e41c13041e0241c908279013830241e704c8421c830e410721e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1678 : run (boxS T true true) 60 7741440 8699904 73728 147456 16384 20480 0x30e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
