import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3643 : run (boxR T) 60 1179648 655360 131072 131072 278528 286720 0x210870824209e0c107908421c209082783041e702409c3821038702409e4090270e038421c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3644 : run (boxR T) 60 1179648 917504 131072 131072 278528 286720 0x10708421e0c1079041c209082783041e70409c3809087080e409e4090270e08421c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
