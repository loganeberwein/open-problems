import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1728 : run (boxS T true true) 60 8110080 8994816 147456 147456 0 8192 0x10708421e08421c9041c21382108727041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1729 : run (boxS T true true) 60 8110080 9289728 147456 147456 0 8192 0x10708421e0824209c9041c21087820908727041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
