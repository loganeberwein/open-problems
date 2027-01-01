import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p426 : run (boxS T true false) 60 8552448 786432 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c380c90327041e41070e03240c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p427 : run (boxS T true false) 60 9142272 524288 294912 524288 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e041c1078107041e4c107041e041c10793b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
