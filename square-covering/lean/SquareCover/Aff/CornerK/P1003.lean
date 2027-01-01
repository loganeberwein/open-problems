import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2681 : run (boxR T) 60 1900544 1638400 65536 65536 139264 147456 0x30e0c3900c39c030e781304e70c3830e4030e700c9e04c139e04c13830e421c1304e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2682 : run (boxR T) 60 1900544 1769472 65536 65536 139264 147456 0x10830e704209e0830e430e01c079c20c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
