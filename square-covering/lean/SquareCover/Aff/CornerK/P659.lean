import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1757 : run (boxS T true true) 60 6488064 8847360 589824 589824 8192 16384 0x107041e041304e01c079c104c1380701e7b041c1078104c1380701e7041304e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1758 : run (boxS T true true) 60 7667712 5308416 589824 589824 8192 16384 0x107041e02409c9041c10780902727041e041c10878090272410708421e02409c9c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
