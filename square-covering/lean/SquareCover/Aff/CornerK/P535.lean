import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1425 : run (boxS T true true) 60 7962624 3244032 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1426 : run (boxS T true true) 60 7372800 3833856 294912 294912 0 8192 0x130e041c10790c8107041e70c8107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1427 : run (boxS T true true) 60 7225344 4423680 147456 294912 0 8192 0x41c1079030e41c0c3907830e0c90c380c39030e7030e40c39e70c38430e03240c39c1030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
