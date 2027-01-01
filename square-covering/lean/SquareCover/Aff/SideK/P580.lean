import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1673 : run (boxS T true true) 60 7520256 8699904 147456 147456 16384 24576 0x107041e0c38107041e4107041e041c1079c30e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1674 : run (boxS T true true) 60 7225344 9142272 147456 294912 16384 24576 0x107041e0409c10279041c107801c0790107041e700701e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1675 : run (boxS T true true) 60 7520256 9142272 147456 294912 16384 24576 0x107041e0409c10279041c107801c0790107041e700701e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
