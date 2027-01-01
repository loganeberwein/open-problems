import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2608 : run (boxR T) 60 1900544 1769472 65536 65536 131072 135168 0x1304e0c39080e704c10780902703840e1e430409e02409c0e10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2609 : run (boxR T) 60 1900544 1769472 65536 65536 135168 139264 0x701e040c39c1030e79024c093830e701c0781030e70409e4093024e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2610 : run (boxR T) 60 2031616 1638400 65536 65536 131072 139264 0x21070841e04c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
