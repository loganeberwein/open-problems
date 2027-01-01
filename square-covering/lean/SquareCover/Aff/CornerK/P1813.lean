import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4792 : run (boxR T) 60 327680 655360 65536 131072 368640 376832 0x209083270841e0830e41c1079041c381070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4793 : run (boxR T) 60 458752 655360 65536 131072 368640 376832 0x10827024209e0824209c20903830e79080e4209c320c90827830e0c390c83270c824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4794 : run (boxR T) 60 393216 917504 131072 131072 368640 376832 0x30e0c07901c10781070409e701c078107041e4102704209e024209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
