import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3607 : run (boxR T) 60 983040 1769472 65536 65536 274432 278528 0x9304e04c209082790420c9c0780870409e70c81070e404c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3608 : run (boxR T) 60 917504 1966080 131072 131072 270336 278528 0x20c908327041e0824209c32090c82790824102701e01c39c10c87820908708243209e70c81070e430e0409c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
