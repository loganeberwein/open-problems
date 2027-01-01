import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5062 : run (boxR T) 60 917504 131072 131072 131072 393216 401408 0x30e0c390209c087808270e70c1078107080e42039e43041e041c2039080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5063 : run (boxR T) 60 917504 393216 131072 131072 393216 401408 0x30e0c1390c3830e701c1380701e4302409e041c2039080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5064 : run (boxR T) 60 589824 655360 65536 131072 393216 401408 0x2090c38270421e0841c1390841c13830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
