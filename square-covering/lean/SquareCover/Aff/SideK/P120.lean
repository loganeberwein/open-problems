import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p363 : run (boxS T true false) 60 7667712 1572864 589824 524288 24576 32768 0xe0c3900e70c3830e40e0c39e02409c03907b0c3830e430e0c39c30e0c390c3830e780e0c3900e70c3830e40e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p364 : run (boxS T true false) 60 8552448 1572864 294912 524288 24576 32768 0x107041e041c1079041c1078107041e70c81070e432041c39e041c1078107041e430409e041c1079c3204c390c830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
