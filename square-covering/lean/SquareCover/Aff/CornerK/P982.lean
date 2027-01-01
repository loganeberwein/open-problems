import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2632 : run (boxR T) 60 1605632 720896 32768 65536 139264 143360 0x130e0c390270c3830e409e0c384209c08279087 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2633 : run (boxR T) 60 1671168 720896 32768 65536 139264 143360 0xe0c1390704c2107821304e4e00e41c138130e4c30e0c390827904c38327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2634 : run (boxR T) 60 1638400 720896 65536 65536 143360 147456 0x20203939080e700e4c0e04c390783024e024c39070c3830e4e43041e041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
