import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2595 : run (boxR T) 60 1900544 1376256 65536 65536 131072 139264 0x103830e7082430e0c39e080e430e0c39c3041e041c2108790c107810708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2596 : run (boxR T) 60 1900544 1507328 65536 65536 131072 139264 0x107080e42039e080e42039c3041e02409c2108790c1078090708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2597 : run (boxR T) 60 2031616 1441792 65536 131072 131072 139264 0xe0c10790c383040e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
