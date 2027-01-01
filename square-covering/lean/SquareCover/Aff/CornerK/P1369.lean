import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3661 : run (boxR T) 60 196608 1507328 65536 65536 278528 282624 0x2090827082421e0824209c209390824c3820930e70c383243209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3662 : run (boxR T) 60 196608 1507328 65536 65536 282624 286720 0x8270824209e0209c209082790824209c382090870e7084c3830e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3663 : run (boxR T) 60 327680 1114112 65536 65536 278528 286720 0x20c908270241e0824209c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
