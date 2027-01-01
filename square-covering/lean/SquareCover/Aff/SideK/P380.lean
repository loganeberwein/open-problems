import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1093 : run (boxS T true true) 60 8589312 4460544 36864 36864 22528 24576 0x30e0c39041c1078107041e7041c83241072041c9e0c380701e4107041e041c1079c3201c9041c810701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1094 : run (boxS T true true) 60 8589312 4534272 36864 36864 22528 24576 0x1070c824107209e041c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
