import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1166 : run (boxS T true true) 60 8921088 4644864 73728 73728 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1167 : run (boxS T true true) 60 8921088 4644864 73728 73728 18432 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1168 : run (boxS T true true) 60 9031680 4460544 36864 36864 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
