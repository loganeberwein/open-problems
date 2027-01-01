import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4212 : run (boxR T) 60 2031616 1769472 65536 65536 311296 319488 0x30e0c1390270c381304e42039e01c07830e430e04c1079c10270409e01c0790c10781070842039e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4213 : run (boxR T) 60 1900544 1900544 65536 65536 311296 315392 0x2090c07830e700780e4082708421e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
