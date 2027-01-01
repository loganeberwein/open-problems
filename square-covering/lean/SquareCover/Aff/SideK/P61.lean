import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p177 : run (boxS T true false) 60 4497408 3866624 73728 65536 20480 24576 0x30e700c39e030e0c39c0c38304e79c001c079c00701e7801c078107041e700701e041c1079e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p178 : run (boxS T true false) 60 4644864 3735552 73728 65536 20480 22528 0x107041e041c1079041c1078107041e7041c20907810708241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
