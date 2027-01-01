import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1684 : run (boxS T true true) 60 6782976 7667712 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1685 : run (boxS T true true) 60 6045696 8552448 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79040c39c1030e78041c10790c381304e70107041e430e04c0939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
