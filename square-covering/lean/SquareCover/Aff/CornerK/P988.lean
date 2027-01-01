import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2646 : run (boxR T) 60 917504 1310720 131072 262144 139264 147456 0x107041e0c390c382704c13830e430e09e08430e0c930840c39e0840e0c39c10c383279c210430e0c9c087808701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2647 : run (boxR T) 60 655360 1835008 131072 262144 139264 147456 0x107041e08070e410870421e0c39c20c3901c07830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
