import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1802 : run (boxS T true true) 60 8626176 4866048 73728 147456 32768 36864 0x2090827208421c079082407201c9c3820c07901c38107041e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1803 : run (boxS T true true) 60 8773632 4866048 73728 147456 32768 36864 0x107041e041c1079040701e01c079c101c0780701e780901c078107041e7080e40701e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
