import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p797 : run (boxS T true true) 60 2064384 6193152 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p798 : run (boxS T true true) 60 2064384 6782976 294912 294912 16384 24576 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p799 : run (boxS T true true) 60 294912 7667712 294912 589824 16384 24576 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
