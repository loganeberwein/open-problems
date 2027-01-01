import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1752 : run (boxS T true true) 60 9289728 9142272 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1753 : run (boxS T true true) 60 5308416 5898240 589824 1179648 8192 16384 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
