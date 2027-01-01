import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2592 : run (boxR T) 60 1900544 1114112 65536 65536 131072 139264 0x10700e42039e080e42039c3041e041c2108790c10780902708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2593 : run (boxR T) 60 1900544 1245184 65536 65536 131072 139264 0x1070830e42039e04c3830e42039c3041e0240c39c0e0c90c38130e790c107810708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2594 : run (boxR T) 60 2031616 1179648 65536 131072 131072 139264 0xe0c0c1390790383041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
