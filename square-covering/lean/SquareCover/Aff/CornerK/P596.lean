import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1602 : run (boxS T true true) 60 6193152 589824 294912 589824 32768 40960 0x10c3830e70430e0c39e0830e430e0c39c090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1603 : run (boxS T true true) 60 6782976 589824 294912 589824 32768 40960 0x90c38107041e702430e041c1079e0c3830e430e0c39c20c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1604 : run (boxS T true true) 60 6488064 1769472 589824 589824 32768 40960 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
