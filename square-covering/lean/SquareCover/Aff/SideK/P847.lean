import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2449 : run (boxR T) 60 1966080 1310720 131072 262144 139264 147456 0x380e70430e0c03830e79e0107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2450 : run (boxR T) 60 1835008 1835008 262144 262144 139264 147456 0xe0c10387b0c38007901c07800e409e70078301e40827040700c9e041c139e0c30e10879ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2451 : run (boxR T) 60 262144 524288 262144 524288 147456 155648 0x20930e01c3b00e1c30e0c390c83278209070824ee04c382c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
