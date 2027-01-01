import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p207 : run (boxS T true false) 60 4534272 3735552 36864 65536 24576 26624 0xe039c0c3830e7908241c30e0c390380e78209070c3830e40e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p208 : run (boxS T true false) 60 4497408 3735552 73728 65536 26624 28672 0x21c0c380e780e039070c3830e40e039e700c3830e70320c9e0c3830e430e0c39c070e01c390c8279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p209 : run (boxS T true false) 60 4497408 3866624 73728 65536 24576 28672 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
