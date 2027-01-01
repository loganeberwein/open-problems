import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2665 : run (boxR T) 60 1638400 1245184 65536 65536 143360 147456 0x200c393908301e704c0e0c13907830e0c39070c38070e4e43041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2666 : run (boxR T) 60 1769472 1179648 65536 131072 139264 147456 0x10702409e00e409c0e0c039079038302409e79041c09027809027038302409e40e0c090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
