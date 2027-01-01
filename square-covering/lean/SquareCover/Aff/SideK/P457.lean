import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1326 : run (boxS T true true) 60 8589312 4497408 36864 73728 26624 28672 0x2090827208421c079082407201c9c382101c807041e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1327 : run (boxS T true true) 60 8663040 4497408 36864 73728 26624 28672 0x107041e041c1079040701e01c079c101c0780701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1328 : run (boxS T true true) 60 8626176 4644864 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
