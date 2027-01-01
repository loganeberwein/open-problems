import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1494 : run (boxS T true true) 60 9289728 4276224 147456 147456 4096 8192 0x30e01c0790c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1495 : run (boxS T true true) 60 9289728 4571136 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1496 : run (boxS T true true) 60 5013504 589824 294912 589824 8192 16384 0x107041e01c84107041e041c1079c1041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1497 : run (boxS T true true) 60 5603328 589824 294912 589824 8192 16384 0x1087041e01c0784107041e041c1079c0701e1041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
