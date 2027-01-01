import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2606 : run (boxR T) 60 1769472 2031616 65536 65536 131072 139264 0x3041e041c0902790c107810702409e700e4039c3832403900e701e0c39e0421c38324210870e0c9c2108279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2607 : run (boxR T) 60 1900544 1638400 65536 65536 131072 139264 0x2107080e42039e080e42039c302409e02409c2108790c090780902708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
