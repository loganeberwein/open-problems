import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1720 : run (boxS T true true) 60 7225344 8552448 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790c381304e70107041e430e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1721 : run (boxS T true true) 60 7520256 8552448 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790c38107041e70107041e430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
