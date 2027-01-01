import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1269 : run (boxS T true true) 60 4276224 8699904 147456 147456 4096 8192 0x1070209082780824209e40824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1270 : run (boxS T true true) 60 4571136 8404992 147456 147456 0 8192 0x1030e7040c39e0107041e430e030e41c0c139079c041c10790c3804c1390701304e41e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1271 : run (boxS T true true) 60 4571136 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
