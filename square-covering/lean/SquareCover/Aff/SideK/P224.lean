import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p643 : run (boxS T true false) 60 4792320 3473408 73728 65536 32768 36864 0x30e0c390380e70c1078304e430e0c39e0c3830e40e039c304e0c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p644 : run (boxS T true false) 60 4792320 3604480 73728 65536 32768 36864 0xc3830e700701e01c079e0301e4304e0c39c01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p645 : run (boxS T true false) 60 4939776 3538944 73728 131072 32768 36864 0x827030e0c39e030e4209c0c390c3830e79041c0e0390781070380e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
