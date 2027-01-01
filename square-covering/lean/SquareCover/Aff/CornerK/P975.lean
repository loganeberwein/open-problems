import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2611 : run (boxR T) 60 2031616 1769472 65536 65536 131072 139264 0x701e040c39c1030e79030e4c093830e701c0781030e7040c39e4093024e0c39e04c13830e421c1304e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2612 : run (boxR T) 60 1900544 1900544 65536 65536 131072 139264 0x90c3830e7080e430e0c39e0c380701e40701e0421c10879c3041e041c0e10387901c107810870107840e1e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
