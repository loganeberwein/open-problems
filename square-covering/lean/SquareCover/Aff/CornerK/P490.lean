import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1307 : run (boxS T true true) 60 3833856 6488064 294912 589824 16384 24576 0x1072041c1079041c8107041e7041c10781072410704e041c9e041c8107041e41072041c1079c1072041c9041c810727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1308 : run (boxS T true true) 60 4423680 6488064 294912 589824 16384 24576 0x107041e041c010790078041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1309 : run (boxS T true true) 60 2949120 8257536 589824 1179648 16384 24576 0x107041e040c39c10327b041c107810270409ee0241c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
