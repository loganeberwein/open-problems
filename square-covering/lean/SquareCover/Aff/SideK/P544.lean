import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1571 : run (boxS T true true) 60 8110080 6782976 147456 294912 16384 24576 0x701e0409c20107908041e79041c090278090270383041e4041e041c090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1572 : run (boxS T true true) 60 8331264 4866048 73728 147456 16384 20480 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1573 : run (boxS T true true) 60 8478720 4792320 73728 73728 16384 20480 0x10720409c9041c80902727041e08421c8107041e42108701e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1574 : run (boxS T true true) 60 8478720 4939776 73728 73728 16384 20480 0x1072041c9041c810727041e041c810724210872041c079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
