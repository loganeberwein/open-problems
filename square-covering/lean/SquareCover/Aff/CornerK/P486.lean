import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1296 : run (boxS T true true) 60 3981312 9289728 147456 147456 8192 16384 0x72041c9041c81072702409e041c8107241072041c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1297 : run (boxS T true true) 60 4423680 8847360 294912 589824 8192 16384 0x107041e0241304e0c39c0904c13830009e40139e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1298 : run (boxS T true true) 60 589824 5308416 589824 589824 16384 24576 0x107041e041c107b041c0e0107903804e781070824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
