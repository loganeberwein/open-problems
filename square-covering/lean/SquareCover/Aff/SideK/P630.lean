import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1809 : run (boxS T true true) 60 9068544 4866048 73728 147456 32768 36864 0x107041e041c10790430e01c079c10c0780701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1810 : run (boxS T true true) 60 8921088 4866048 73728 147456 36864 40960 0x107041e041c10790430e0c39c10c3830e7810c3830e70430e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1811 : run (boxS T true true) 60 9068544 4866048 73728 147456 36864 40960 0x107041e041c10790420c39c10c3830e7810c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
