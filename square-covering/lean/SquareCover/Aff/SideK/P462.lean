import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1338 : run (boxS T true true) 60 8626176 4644864 73728 73728 28672 32768 0x1070409e041c1079041c0908278107041e7040c9e041c1078107041e4107041e041c1079c1072041c9041c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1339 : run (boxS T true true) 60 8773632 4497408 73728 73728 28672 30720 0x107041e041c1079041c100e7810c3830e70430e0c39e7041c1078107041e41030e7040c39e0430e0c39c10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
