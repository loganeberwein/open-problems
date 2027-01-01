import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1673 : run (boxS T true true) 60 5160960 8404992 147456 147456 0 8192 0x1030e7040c39e010701e430e030e4c0c3939c01c0790c380c393030e41e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1674 : run (boxS T true true) 60 5160960 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c107901304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1675 : run (boxS T true true) 60 4866048 9142272 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
