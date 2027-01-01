import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3584 : run (boxR T) 60 65536 2031616 65536 65536 270336 274432 0x30824209e0c082790824209c209382108270824209e7082409c3820908270e430824209e009c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3585 : run (boxR T) 60 65536 2031616 65536 65536 274432 278528 0x108270824209e021c209082790824209c3820908270824e7024c3820930e430209e0c08279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
