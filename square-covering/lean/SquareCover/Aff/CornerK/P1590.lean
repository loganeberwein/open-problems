import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4217 : run (boxR T) 60 131072 262144 131072 262144 319488 327680 0x70e01c07904c38130e70c830e430e0c39e0c3830e4320c9c3209087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4218 : run (boxR T) 60 393216 131072 131072 131072 319488 327680 0x1070e04c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4219 : run (boxR T) 60 393216 393216 131072 131072 319488 327680 0xe0908270c83241e0824209c209079041c1078107041e70824209c090782090708241e41304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
