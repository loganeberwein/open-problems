import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2657 : run (boxR T) 60 1179648 1703936 131072 131072 139264 147456 0x30e040c39c1030e790240701e09c0901c3827830e09070c3841e70c38030e700c39e4090c38702430e1e0c3841c30e1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2658 : run (boxR T) 60 1179648 1966080 131072 131072 139264 147456 0x10830e70420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2659 : run (boxR T) 60 1376256 1703936 65536 131072 139264 147456 0x701e040c39c1030e790240701e09c0901c07827830e09070c38241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
