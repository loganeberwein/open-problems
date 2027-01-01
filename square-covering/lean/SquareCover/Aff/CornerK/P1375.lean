import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3677 : run (boxR T) 60 65536 1769472 65536 65536 282624 286720 0x3024209e0c209082790824209c2090878209082708241e70824209c138209070e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3678 : run (boxR T) 60 196608 1638400 65536 65536 278528 282624 0x30e0c390c090827830824209e70209c209082782090827082421e420908270e0824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
