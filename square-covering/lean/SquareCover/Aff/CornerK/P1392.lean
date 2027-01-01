import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3723 : run (boxR T) 60 1703936 1179648 131072 131072 278528 286720 0x2090c8270824209e04209c10879024c09383209027082409e7084209c10878107041e4093024e08409c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3724 : run (boxR T) 60 1703936 1441792 131072 131072 278528 286720 0x70e0c390421c10780701e70c3830e410701e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3725 : run (boxR T) 60 1900544 1179648 65536 131072 278528 286720 0x30e090c3830e70c82430e0c39e084209c2108279024c093830e090270c382409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
