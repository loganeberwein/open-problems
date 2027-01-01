import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3672 : run (boxR T) 60 458752 1376256 65536 65536 278528 286720 0x10704e041c1390813270c3830e40e039e041c1078070241e41072041c139c30e04c390380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3673 : run (boxR T) 60 458752 1507328 65536 65536 278528 282624 0xe039008278021e70209c30e0c390827830824209e42090827024e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
