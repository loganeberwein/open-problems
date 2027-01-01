import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1903 : run (boxS T true true) 60 8552448 5013504 294912 294912 57344 65536 0x90c8072701e0c807241072041c9c1079041c8107241072041c9c10781072041c9041c810727041e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1904 : run (boxS T true true) 60 8552448 5603328 294912 294912 57344 65536 0x1072041c9041c810270e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1905 : run (boxS T true true) 60 8921088 4866048 73728 147456 57344 61440 0x107041e041c10790c38241304e0c39c301e0107904c107807041e7810c38270430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
