import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1214 : run (boxS T true true) 60 2064384 7667712 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1215 : run (boxS T true true) 60 1327104 8404992 147456 147456 0 8192 0x10701e0107041e430e01304e4c04c13939c041c10790c3804c139301304e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1216 : run (boxS T true true) 60 1327104 8699904 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
