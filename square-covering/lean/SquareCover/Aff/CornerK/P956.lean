import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2563 : run (boxR T) 60 1900544 851968 65536 65536 131072 139264 0x103830e700e4301e009c0879e080e4301e039c3041e02409c2108790c10780902708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2564 : run (boxR T) 60 1900544 983040 65536 65536 131072 139264 0x107080e42039e080e42039c3041e02409c2108790c10780902708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2565 : run (boxR T) 60 2031616 917504 65536 131072 131072 139264 0xe0c1079024c210278080e7040e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
