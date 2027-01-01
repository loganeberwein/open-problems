import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p173 : run (boxS T true false) 60 4534272 3735552 36864 65536 20480 22528 0x30e0c390380e70c3830e430e0c39e0c3830e40e039c30e0c390c3830e79041c0e039082781070380e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p174 : run (boxS T true false) 60 4460544 3702784 36864 32768 22528 24576 0x30e0c390c83270c83241e0c3830e421c3209079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
