import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p856 : run (boxS T true true) 60 4571136 8552448 147456 294912 16384 24576 0x107041e0107041e42041c1079c041c107908107041e7904c13830e04c139070c381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p857 : run (boxS T true true) 60 4423680 9142272 294912 294912 16384 24576 0x107041e041c1079041c10781030e7040c39e7041c1078107041e4107041e040c39c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
