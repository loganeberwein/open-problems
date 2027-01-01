import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2416 : run (boxR T) 60 1441792 1966080 131072 131072 131072 139264 0x3800e7020c39e70824070e043009e00e1c101c3879c090c8090870e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2417 : run (boxR T) 60 1638400 1179648 65536 131072 131072 139264 0x3210138130e7030e0c9e0321c39004e70321c3824024e03824c139e0840c93084e0c39c0c383279087 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2418 : run (boxR T) 60 1769472 1114112 65536 65536 131072 139264 0x1321 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
