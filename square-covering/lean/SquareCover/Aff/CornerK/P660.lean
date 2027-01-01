import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1759 : run (boxS T true true) 60 7667712 6488064 589824 589824 8192 16384 0x41e041c9010780902727041e01c09027809027241070241e02409c9c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1760 : run (boxS T true true) 60 8552448 5308416 294912 589824 8192 16384 0x41c10790107041e7041c8107041e41072041c1079e0107041e40c139c1072041c1079041c8107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
