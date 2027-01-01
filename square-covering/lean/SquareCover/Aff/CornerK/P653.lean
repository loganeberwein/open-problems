import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1741 : run (boxS T true true) 60 8404992 8699904 147456 147456 0 8192 0x10708041e4201079e0107041e4041c1079c1070824209e02409c1079041c2090827809027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1742 : run (boxS T true true) 60 8699904 8404992 147456 147456 0 8192 0x1030e7040c39e0107041e41304e041c1079c041c107904c138107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1743 : run (boxS T true true) 60 8699904 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
