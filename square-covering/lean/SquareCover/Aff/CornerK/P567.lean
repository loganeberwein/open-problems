import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1518 : run (boxS T true true) 60 9142272 294912 294912 294912 8192 16384 0x107041e041c1079041c10780c3907030e41e7041c1078107041e4107041e0830e41c20c39079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1519 : run (boxS T true true) 60 9142272 884736 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
