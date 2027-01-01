import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1391 : run (boxS T true true) 60 7372800 294912 294912 294912 0 8192 0x107041e041c1079040c39c1030e7810c3830e70430e0c39e7041c38107041e41030e7040c39e0430e0c39c10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1392 : run (boxS T true true) 60 7372800 884736 294912 294912 0 8192 0x107041e041c1079041c1078107041e70c38107041e4070e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
