import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1241 : run (boxS T true true) 60 2506752 8404992 147456 147456 0 8192 0x107041e0107041e430e0c381304e4c30e04c13939c041c10790c3830e04c13930c381304e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1242 : run (boxS T true true) 60 2506752 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
