import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4093 : run (boxR T) 60 393216 131072 131072 131072 311296 319488 0x130e04c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4094 : run (boxR T) 60 393216 393216 131072 131072 311296 319488 0x20908270841e082421c1079041c1078107041e708241c2107810704e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4095 : run (boxR T) 60 131072 786432 131072 262144 311296 319488 0x30e0c390c3830e70c832430e0c9e0c3830e430e01c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
