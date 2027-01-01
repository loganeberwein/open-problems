import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4428 : run (boxR T) 60 327680 917504 65536 131072 335872 344064 0xe0390c3830e70c38324209e0c3830e430e0c9c320c9082790c8324209c209078320908270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4429 : run (boxR T) 60 458752 851968 65536 65536 335872 344064 0x30e0c390c3830e70c3830e4070e0c39e0c3830e4301e0c079c30e0c3904c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4430 : run (boxR T) 60 458752 983040 65536 65536 335872 344064 0x2090827082430e0c39e08240e039c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
