import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5145 : run (boxR T) 60 1441792 131072 131072 131072 401408 409600 0x30e0c3908270c3830e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5146 : run (boxR T) 60 1376256 393216 65536 131072 401408 409600 0x70e01c90c38304e7084320c9e04130e04c39c1079080e41c30e0c390780e0c39070c3830e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5147 : run (boxR T) 60 1507328 393216 65536 131072 401408 409600 0x30e0139082704c13813041e42039e04c1381304e4209c10701e01c07903830e7904c10781070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
