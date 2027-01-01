import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1564 : run (boxS T true true) 60 9142272 1474560 294912 294912 16384 24576 0x701e041c1079041c1078107041e701c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1565 : run (boxS T true true) 60 9142272 2064384 294912 294912 16384 24576 0x2041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1566 : run (boxS T true true) 60 7667712 2949120 589824 589824 16384 24576 0x201079080e70409e0830e420c39c0c90830e7b041c107809083270409ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
