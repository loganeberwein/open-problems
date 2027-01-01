import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1329 : run (boxS T true true) 60 8626176 4644864 73728 73728 26624 28672 0x107041e041c1079041c1078107041e7041c82108724090827208421c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1330 : run (boxS T true true) 60 8736768 4497408 36864 73728 24576 26624 0x107041e041c1079040701e01c079c101c0780701e7820901c078107041e7082407041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
