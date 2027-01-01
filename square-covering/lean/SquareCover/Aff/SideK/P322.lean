import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p918 : run (boxS T true true) 60 4128768 6488064 589824 589824 40960 49152 0x107041e041c107b0c38107041e430e041c9c10781072041c9041c810727041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p919 : run (boxS T true true) 60 2949120 7667712 589824 589824 40960 49152 0x90270824209e024039c20908327b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p920 : run (boxS T true true) 60 2949120 8847360 589824 589824 40960 49152 0x1070078107041e4041e041c1079e04c13084e041c1390827b0c841c10781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
