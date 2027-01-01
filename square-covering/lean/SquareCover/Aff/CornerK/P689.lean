import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1841 : run (boxS T true true) 60 7667712 5898240 589824 1179648 57344 65536 0x20b03801ee0c380701ec0704209e04209c0908327bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1842 : run (boxS T true true) 60 8552448 5308416 294912 589824 57344 65536 0x20c901c810727041e041c81072410c832701e04320c9c079c10c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1843 : run (boxS T true true) 60 8994816 5013504 147456 294912 57344 65536 0x107041e041c10790430e0c079c10c0780701e78101c07830e704070e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
