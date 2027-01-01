import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4481 : run (boxR T) 60 589824 1900544 65536 65536 339968 344064 0x7041e0c082790824209c209382090c3830e708240c9e7041c381082704e430e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4482 : run (boxR T) 60 589824 2031616 65536 65536 335872 344064 0x108270382430e01c1079e02420c39c2090c02783021e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4483 : run (boxR T) 60 720896 1966080 65536 131072 335872 344064 0x7041e0409c1082790240e01c079c2090c082780700e1e7830e0c390c38270c381304e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
