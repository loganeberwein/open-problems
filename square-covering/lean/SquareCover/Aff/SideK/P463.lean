import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1340 : run (boxS T true true) 60 8773632 4497408 73728 73728 30720 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1341 : run (boxS T true true) 60 8773632 4644864 73728 73728 28672 30720 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1342 : run (boxS T true true) 60 8773632 4644864 73728 73728 30720 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
