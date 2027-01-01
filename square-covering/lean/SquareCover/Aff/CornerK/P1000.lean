import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2674 : run (boxR T) 60 1638400 1769472 65536 65536 143360 147456 0xe0c10790383041e7041c09027821070e410702409e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2675 : run (boxR T) 60 1769472 1638400 65536 65536 139264 147456 0x320c39009c027813270830e4027009e09e0c3830e42039c3041e0841c20902790c107810702409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2676 : run (boxR T) 60 1769472 1769472 65536 65536 139264 147456 0x102702409e0830e430e01c079c0e041c0902790c07810702409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
