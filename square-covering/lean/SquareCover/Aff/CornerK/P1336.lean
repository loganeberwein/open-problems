import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3580 : run (boxR T) 60 196608 1769472 65536 65536 270336 274432 0x8270824209e0c209082790824209c093820908270824e7024c0827820930209e408270824209e0209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3581 : run (boxR T) 60 196608 1769472 65536 65536 274432 278528 0x20908270824e084209c209082790824c382090270e70c3830e430824209e009c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
