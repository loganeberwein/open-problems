import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2669 : run (boxR T) 60 1769472 1441792 65536 131072 139264 147456 0x2107082409e080e42039c30e0c0902790c38302409e79040e0c39c090c383278090c3830e7038302409e430e0c09079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2670 : run (boxR T) 60 1966080 1310720 131072 262144 139264 147456 0x3209070841e04c139080e70841c2107813041e430e0c103830e79e0241c0e0c10790383041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
