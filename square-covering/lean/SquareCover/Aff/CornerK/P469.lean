import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1251 : run (boxS T true true) 60 3833856 7962624 294912 294912 0 8192 0x20908272041c8107241072041c9c10790824209c81072041c9041c810727041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1252 : run (boxS T true true) 60 4276224 7225344 147456 147456 0 8192 0x824209e041c041e0041c90132790107802409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1253 : run (boxS T true true) 60 4276224 7520256 147456 147456 0 8192 0x824209e0107041e40139c041e041c2041c9081072790107810708107242041c9e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
