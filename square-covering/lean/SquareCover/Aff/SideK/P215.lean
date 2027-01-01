import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p621 : run (boxS T true false) 60 4939776 3801088 73728 131072 24576 28672 0x30e0c39c0c07813041e780c0790c3830e700701e413041e04c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p622 : run (boxS T true false) 60 4866048 3801088 147456 131072 28672 32768 0x30e700c079e70001c079c00701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p623 : run (boxS T true false) 60 4866048 4063232 147456 131072 24576 32768 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p624 : run (boxS T true false) 60 5160960 3932160 147456 262144 24576 32768 0x1c079c0070039e7801c0781070241e70027030e0c39e030e4209c0c390c3830e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
