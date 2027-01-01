import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2425 : run (boxR T) 60 262144 524288 262144 524288 139264 147456 0x1301e03b01c30e0c390c81070e780e03908270c8324ee04c380ec130e0cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2426 : run (boxR T) 60 786432 524288 262144 524288 139264 147456 0xe4e0430e0c39c0c3830e7b0c3830e4c30e090827810c3830e704321ee0830ec0e039308324e01cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2427 : run (boxR T) 60 1310720 262144 262144 262144 139264 147456 0x2030e0c9c0827b008272e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
