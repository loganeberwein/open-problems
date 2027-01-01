import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3641 : run (boxR T) 60 1179648 393216 131072 131072 278528 286720 0x21070824209e0c1079041c21082783041e702409c10782108702409e409027041e08421c0908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3642 : run (boxR T) 60 1441792 262144 131072 262144 278528 286720 0xe090c383270c1380e430e039e04c13830e4070e01c39c107084209e0c0790421c0e03908278130824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
