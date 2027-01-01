import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4381 : run (boxR T) 60 458752 1703936 65536 131072 327680 335872 0x20908270824209e0830e4209c20c390827908241c2090782090827082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4382 : run (boxR T) 60 327680 1900544 65536 65536 327680 335872 0x30e0c390c83270c3830e4209e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4383 : run (boxR T) 60 327680 2031616 65536 65536 327680 331776 0x20908702421e0830e4209c10790c381304e70421c13810701e430e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
