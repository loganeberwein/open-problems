import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3626 : run (boxR T) 60 655360 393216 131072 131072 278528 286720 0x20908270841e0841c1079041c1078107041e7041c1078107041e410704e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3627 : run (boxR T) 60 917504 131072 131072 131072 278528 286720 0x2090380e70c83241e08240e039c320c90790c83241c10782090704e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
