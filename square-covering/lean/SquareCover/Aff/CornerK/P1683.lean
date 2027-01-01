import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4455 : run (boxR T) 60 1966080 131072 131072 131072 335872 344064 0x20902708241e0830e4209c2090279041c10780907041e7041c03907820902703830e41e4107041e02409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4456 : run (boxR T) 60 1900544 393216 65536 131072 335872 344064 0x10702409e02409c10790c3830e40e039c3210c3830e7830e0c90c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
