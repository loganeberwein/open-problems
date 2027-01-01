import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1231 : run (boxS T true true) 60 3833856 5013504 294912 294912 0 8192 0x20908272041c8410721c10790824209c81072104c87041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1232 : run (boxS T true true) 60 3833856 5603328 294912 294912 0 8192 0x20908272041c8410721c10790824209c810721041c87041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
