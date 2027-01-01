import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1107 : run (boxS T true true) 60 8810496 4460544 36864 36864 22528 24576 0x20c39041c1078107041e703830e4107041e041c1079e0c3830e4107041e041c1079c30e0c39041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1108 : run (boxS T true true) 60 8810496 4534272 36864 36864 22528 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1109 : run (boxS T true true) 60 8773632 4644864 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
