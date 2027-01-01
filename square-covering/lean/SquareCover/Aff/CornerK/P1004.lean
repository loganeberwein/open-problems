import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2683 : run (boxR T) 60 2031616 1638400 65536 65536 139264 147456 0x30e0c3900c39c030e7821304e70c3830e4030e700c39e04c139e0430e1c13830e421c1304e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2684 : run (boxR T) 60 2031616 1769472 65536 65536 139264 147456 0x10830e70420c39e0830e430e009c079c20c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2685 : run (boxR T) 60 1966080 1966080 131072 131072 139264 147456 0x20c3901c07810270409e70c107810702409e40704e0409c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
