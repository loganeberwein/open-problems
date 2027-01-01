import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2849 : run (boxR T) 60 131072 786432 131072 262144 172032 180224 0x9087041e0c384c30e1390c3830e70421c10c3827830e130c384e430e0c39e01c3830e41304e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2850 : run (boxR T) 60 393216 786432 131072 262144 172032 180224 0x10870421e0c84c390c3830e70421c1087830384e430e0c39e041c1078070e430e0c39c107041e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
