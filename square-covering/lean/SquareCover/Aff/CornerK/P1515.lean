import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4027 : run (boxR T) 60 196608 1507328 65536 65536 303104 311296 0x2090827007801e430e04c1079e080e401e0079c3041e01c2090279041c138107024e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4028 : run (boxR T) 60 327680 1179648 65536 131072 303104 311296 0x108270830e4209e00e42039c30e0c390c832790824320c9c1382090704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4029 : run (boxR T) 60 458752 1179648 65536 131072 303104 311296 0x1304e041c107904209c0908278108270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
