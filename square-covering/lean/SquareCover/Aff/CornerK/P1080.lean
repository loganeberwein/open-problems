import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2894 : run (boxR T) 60 131072 655360 131072 131072 180224 188416 0x21087041e041c107904c1381304e7041c10781070e41304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2895 : run (boxR T) 60 131072 917504 131072 131072 180224 188416 0x4e04c13900c39c0278107041e70c38301e4027009e04c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2896 : run (boxR T) 60 393216 655360 131072 131072 180224 188416 0xe0c39070c8241e0c841c10790c3830e708241c20908278107041e41304e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
