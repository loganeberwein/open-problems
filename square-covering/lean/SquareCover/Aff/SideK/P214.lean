import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p619 : run (boxS T true false) 60 5160960 3538944 147456 131072 28672 32768 0x107041e041c1079041c1078107041e7041c107810708241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p620 : run (boxS T true false) 60 4792320 3801088 73728 131072 24576 28672 0x701e041c1079c01c078107041e7801c079041c1078107041e700701e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
