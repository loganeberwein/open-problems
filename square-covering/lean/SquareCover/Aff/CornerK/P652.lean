import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1739 : run (boxS T true true) 60 9289728 7962624 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1740 : run (boxS T true true) 60 8404992 8404992 147456 147456 0 8192 0x1030e708041e420c139e0107041e41304e041c1079c1070824209e02409c1079041c20907820c139027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
