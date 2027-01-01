import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1428 : run (boxS T true true) 60 7520256 4423680 147456 294912 0 8192 0x40c9c1079030e41c0c3907830e041c10790c380c39030e7030e40c39e70c380701e430e030e40c39c0c39030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1429 : run (boxS T true true) 60 7962624 3833856 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c1078107041e41070e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
