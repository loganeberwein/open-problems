import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2519 : run (boxR T) 60 1835008 524288 262144 524288 180224 188416 0x90c3827024209e041c107b04209c1078130ee0c382c20c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2520 : run (boxR T) 60 262144 1572864 262144 524288 180224 188416 0x30e0b0c38e083210c3830e7021ec01e04209c10827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2521 : run (boxR T) 60 655360 1310720 131072 262144 180224 188416 0x200e04c39c0c82780c8270e4c321024c3830e7832103830e70321e4c0c870e0c390093804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
