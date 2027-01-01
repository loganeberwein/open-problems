import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2403 : run (boxR T) 60 1835008 262144 262144 262144 131072 139264 0x1e40090279e04c0e0c090279002409e7b0840721c830e01c390870c3830e40e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2404 : run (boxR T) 60 1638400 655360 65536 131072 131072 139264 0x30e0c3900e70c3830e421e0c384320c9c082793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2405 : run (boxR T) 60 1769472 655360 65536 131072 131072 139264 0x304e04c0e0c9032793080e4c138210704e4e0383240e1c13830e4c30e0c3903830e79087 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
