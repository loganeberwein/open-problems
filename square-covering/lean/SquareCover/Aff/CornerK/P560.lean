import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1498 : run (boxS T true true) 60 5308416 1769472 589824 589824 8192 16384 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1499 : run (boxS T true true) 60 6193152 589824 294912 589824 8192 16384 0x30e0c901c3830e70c8430e09e041c1078070e4107041e041c1079c0701e0c9041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1500 : run (boxS T true true) 60 6782976 294912 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
