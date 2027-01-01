import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1670 : run (boxS T true true) 60 7225344 8404992 147456 147456 16384 24576 0xc393030e4e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1671 : run (boxS T true true) 60 7225344 8699904 147456 147456 16384 24576 0x107041e0c38107041e4107041e041c1079c2041c1079041c078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1672 : run (boxS T true true) 60 7520256 8404992 147456 147456 16384 24576 0xc393030e4e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
