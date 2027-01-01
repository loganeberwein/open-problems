import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1804 : run (boxS T true true) 60 8699904 4866048 147456 147456 36864 40960 0x107041e041c10790430e0c39c10c3830e7810c380701e704301e01c079e7041c810724107200724072041c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1805 : run (boxS T true true) 60 8699904 5160960 147456 147456 32768 36864 0x107041e041c1079041c1078107041e7041c81087241027208421c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1806 : run (boxS T true true) 60 8699904 5160960 147456 147456 36864 40960 0x107041e041c1079041c1078107041e70c8107241072041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
