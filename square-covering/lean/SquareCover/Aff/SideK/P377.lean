import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1083 : run (boxS T true true) 60 8810496 4460544 36864 36864 19456 20480 0x701e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1084 : run (boxS T true true) 60 8810496 4534272 36864 36864 18432 20480 0x10830e70420c39e0430e01c079c10c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1085 : run (boxS T true true) 60 8773632 4644864 73728 73728 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
