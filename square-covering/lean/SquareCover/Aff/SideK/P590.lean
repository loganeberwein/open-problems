import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1700 : run (boxS T true true) 60 9142272 8552448 294912 294912 16384 24576 0x107041e0409c10279041c107804c1390701304e41e7041c107810270409e4107041e01304e41c04c139079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1701 : run (boxS T true true) 60 9142272 9142272 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
