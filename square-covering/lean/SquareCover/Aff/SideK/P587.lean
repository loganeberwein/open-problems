import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1692 : run (boxS T true true) 60 8110080 9142272 147456 294912 16384 24576 0x107041e041c0090279000e401079e79041c10780902700041e401079e40010790041e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1693 : run (boxS T true true) 60 8552448 7372800 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c8107241072041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1694 : run (boxS T true true) 60 8552448 7962624 294912 294912 16384 24576 0x107041e041c1079041c1078107041e70c81070e4072041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
