import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p175 : run (boxS T true false) 60 4460544 3768320 36864 32768 22528 24576 0xc0790c138304e700701e4107041e041c139e0c07813041e4304e0c39c0701e041c1079041c13810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p176 : run (boxS T true false) 60 4534272 3735552 36864 65536 22528 24576 0xc390380e7030e430e0c39e0c3830e40e039c30e0c390c3830e7908241c30e0c39082781070c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
