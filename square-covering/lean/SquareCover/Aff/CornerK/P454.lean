import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1220 : run (boxS T true true) 60 1622016 9142272 147456 294912 0 8192 0x107041e0107041e4041c1079c041c10790107041e79041c1078041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1221 : run (boxS T true true) 60 1916928 8404992 147456 147456 0 8192 0x107041e0107041e430e081304e4c04c13939c041c10790c3804c139301304e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1222 : run (boxS T true true) 60 1916928 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
