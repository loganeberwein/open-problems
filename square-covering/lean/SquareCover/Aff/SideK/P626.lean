import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1799 : run (boxS T true true) 60 7667712 5308416 589824 589824 32768 40960 0x90270078041e4041e0090279e08242039c041e041c09082790102781070824209e7b041c8410721c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1800 : run (boxS T true true) 60 7667712 6488064 589824 589824 32768 40960 0x1070240079e0409c20107908041e7b0810724072041c9c10781072041c9041c87041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1801 : run (boxS T true true) 60 8404992 5013504 147456 294912 32768 40960 0x41c901c810727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
