import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1058 : run (boxS T true false) 60 7962624 3670016 294912 524288 16384 24576 0x24c13820c9304e701304e04c139e0c830e4320c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1059 : run (boxS T true false) 60 8552448 3407872 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c380c90327041e41070e03240c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1060 : run (boxS T true false) 60 8552448 3932160 294912 262144 16384 24576 0x30e41c0c3907830e0c39070c3830e41e700c3907024e0c3830e40c9c20c39079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
