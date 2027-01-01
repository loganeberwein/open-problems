import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1401 : run (boxS T true true) 60 8404992 442368 147456 147456 0 8192 0x107041e0107041e4041c1079c2010724041c9c908041c9010727279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1402 : run (boxS T true true) 60 8699904 147456 147456 147456 0 8192 0x30e0c390c3830e70c3830e430e0c39e0107041e430e041c1079c041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1403 : run (boxS T true true) 60 8699904 442368 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
