import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3480 : run (boxR T) 60 360448 1507328 32768 65536 266240 270336 0x870824209e0c21082790824209c2090827820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3481 : run (boxR T) 60 458752 1376256 65536 65536 262144 270336 0x2090078270209c2090827830824209e41070241e041c209079e0824209c0209e0079041c20908278070824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3482 : run (boxR T) 60 458752 1507328 65536 65536 262144 270336 0x210827038243021e039e041c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
