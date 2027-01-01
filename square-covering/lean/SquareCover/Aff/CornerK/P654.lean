import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1744 : run (boxS T true true) 60 8404992 8994816 147456 147456 0 8192 0x10708041e4201079e0107041e4041c1079c10702409e02409c1079041c090827809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1745 : run (boxS T true true) 60 8404992 9289728 147456 147456 0 8192 0x10708041e4201079e0107041e4041c1079c10702409e02409c1079041c09027809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
