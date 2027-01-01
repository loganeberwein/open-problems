import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1207 : run (boxS T true true) 60 737280 8404992 147456 147456 0 8192 0x107041e0107041e430e01304e4c04c13939c041c10790c3804c139301304e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1208 : run (boxS T true true) 60 737280 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1209 : run (boxS T true true) 60 1032192 8404992 147456 147456 0 8192 0x107041e0107041e430e01304e4c04c13939c041c10790c3804c139301304e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
