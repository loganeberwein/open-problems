import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p589 : run (boxS T true false) 60 7962624 1572864 294912 524288 16384 24576 0x30e041c390c381070e70c3830e430e0c39e0c381070e430e041c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p590 : run (boxS T true false) 60 8552448 1310720 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c380c90327041e41070e03240c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
