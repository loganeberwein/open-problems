import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3562 : run (boxR T) 60 196608 1376256 65536 65536 270336 278528 0x3209082708241e0c824209c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3563 : run (boxR T) 60 196608 1507328 65536 65536 270336 278528 0x20908270824e0824209c3904c3830e70c8324209e0824209c3820930e4320c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3564 : run (boxR T) 60 327680 1179648 65536 131072 270336 278528 0x209070e0824c390c8270824209e0824c3821324209c209082790824209c108782090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
