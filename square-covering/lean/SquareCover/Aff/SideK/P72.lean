import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p210 : run (boxS T true false) 60 4644864 3801088 73728 131072 24576 28672 0x701e041c1079c01c078107041e7801c079041c1078107041e700701e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p211 : run (boxS T true false) 60 4571136 3801088 147456 131072 28672 32768 0x701e7001c079e700009c030e79c0030e700c39e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p212 : run (boxS T true false) 60 4571136 4063232 147456 131072 24576 32768 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
