import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3487 : run (boxR T) 60 163840 1769472 32768 65536 266240 270336 0x2090827024209e0824209c209082790824209c209087820908270824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3488 : run (boxR T) 60 229376 1769472 32768 65536 266240 270336 0x3084209e0c082790824209c209027808270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3489 : run (boxR T) 60 65536 1900544 65536 65536 262144 266240 0x20908270824209e0209c209082790824209c209382090827084e70824c38213243209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
