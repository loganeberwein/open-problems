import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3494 : run (boxR T) 60 196608 2031616 65536 65536 262144 270336 0x1082708240e039e041c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3495 : run (boxR T) 60 327680 1638400 65536 65536 262144 270336 0x2090c380e70c2090827830209e420908270824e084209c20908279e0824209c021e0390209c2090827830824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3496 : run (boxR T) 60 327680 1769472 65536 65536 262144 270336 0x1082708240e039e041c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3497 : run (boxR T) 60 458752 1703936 65536 131072 262144 270336 0x107041e041c1079041c1082781027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
