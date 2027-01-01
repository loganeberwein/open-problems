import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4543 : run (boxR T) 60 1638400 851968 65536 65536 344064 352256 0x30e0c3903830e70c3830e430e0c39e0c3832430e0c9c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4544 : run (boxR T) 60 1638400 983040 65536 65536 344064 352256 0x30e0c390c3830e70c3830e430e0c39e0c3832430e0c9c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4545 : run (boxR T) 60 1769472 917504 65536 131072 344064 352256 0x107080e42039e080e42039c30e0c390c3830e79041c2039080e782039080e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
