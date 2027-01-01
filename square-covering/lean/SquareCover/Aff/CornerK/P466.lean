import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1245 : run (boxS T true true) 60 2506752 9142272 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1246 : run (boxS T true true) 60 2801664 9142272 147456 294912 0 8192 0x107041e030e40c39c041c10790107041e79041c10780c39030e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
