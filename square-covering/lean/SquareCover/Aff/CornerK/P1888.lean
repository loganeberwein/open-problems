import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4989 : run (boxR T) 60 1507328 393216 65536 131072 385024 393216 0x10c138130e704321e0430e0c9c10790380e41c30e0c390827830e0c39070c383242039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4990 : run (boxR T) 60 1179648 786432 131072 262144 385024 393216 0x107041e02409c090279041c10782107084e7041c0781027041e4107041e04c139e04c13830e430e09c30e0c390c38304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
