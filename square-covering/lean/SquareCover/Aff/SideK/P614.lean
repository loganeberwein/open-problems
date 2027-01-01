import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1769 : run (boxS T true true) 60 9289728 5750784 147456 147456 24576 32768 0x1030e7040c39e080701e407041e041c1079c201c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1770 : run (boxS T true true) 60 8552448 6488064 294912 589824 24576 32768 0x107041e041c1079041c10278107041e70324041c9e041c0908278107041e41070824209e041c1079c041c90c810727b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
