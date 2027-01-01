import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2613 : run (boxR T) 60 1900544 2031616 65536 65536 131072 139264 0x9027080e42039e0830e420c39c3041e041c2108790c10781070384e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2614 : run (boxR T) 60 2031616 1966080 65536 131072 131072 139264 0x7041e0409c09027902430e0c39c090c3830e7830e0c3901c07810870421e70c380701e40701e0421c10879e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
