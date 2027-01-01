import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1276 : run (boxS T true true) 60 4571136 9142272 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1277 : run (boxS T true true) 60 589824 5308416 589824 589824 8192 16384 0x107041e041c107b041c041e0107901078041e781070380e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
