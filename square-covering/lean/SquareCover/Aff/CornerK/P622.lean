import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1670 : run (boxS T true true) 60 5603328 7667712 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1671 : run (boxS T true true) 60 4866048 8404992 147456 147456 0 8192 0x1030e7040c39e0107041e430e030e41c0c39079c041c10790c380c3907030e41e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1672 : run (boxS T true true) 60 4866048 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
