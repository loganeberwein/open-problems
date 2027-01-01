import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1117 : run (boxS T true true) 60 4423680 1474560 294912 294912 0 8192 0x41c10790107041e70107810708107041e42041c1079e4041e041c2041c107908107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1118 : run (boxS T true true) 60 4423680 2064384 294912 294912 0 8192 0x41c10790107041e70107810708041e4201c1079e4041e041c2041c107908107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
