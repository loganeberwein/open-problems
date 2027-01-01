import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4261 : run (boxR T) 60 2031616 196608 65536 65536 323584 327680 0x13041e04c10790c138304e7041c090781070830e41e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4262 : run (boxR T) 60 1900544 393216 65536 131072 319488 327680 0x90827041e0c830e4320c39c0c9082790c830e408270e01c39c2090c8327830e0c39041c078107041e70832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
