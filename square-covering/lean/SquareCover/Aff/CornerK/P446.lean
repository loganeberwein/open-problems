import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1200 : run (boxS T true true) 60 884736 7667712 294912 589824 0 8192 0x30e041c107908107041e704c138107041e430e041c1079e08107041e4041c1079c2041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1201 : run (boxS T true true) 60 147456 8404992 147456 147456 0 8192 0x107041e0107041e430e01304e4c04c13939c041c0902790c3804c139301304e41e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
