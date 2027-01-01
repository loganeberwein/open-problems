import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1779 : run (boxS T true true) 60 7520256 9289728 147456 147456 24576 32768 0x1070824209e02409c9041c20908278209082727041e08421c842108721c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1780 : run (boxS T true true) 60 7815168 8404992 147456 147456 24576 32768 0x4e409e013082409e0804e41c9013813279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
