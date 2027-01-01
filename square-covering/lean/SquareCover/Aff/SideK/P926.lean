import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2676 : run (boxR T) 60 786432 1310720 262144 262144 393216 401408 0x300e4039e0c03900e7b0c107830e43041e0c39c3210c878041e0c90383270c84321ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2677 : run (boxR T) 60 786432 1835008 262144 262144 393216 401408 0x30409e0c03900e7b0383240e0c9c1087801e0c90c10783270c84321ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2678 : run (boxR T) 60 1572864 1572864 524288 524288 393216 401408 0x3082e02c20c3bb0830ec30e0c3b80e30c380eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
