import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2121 : run (boxR T) 60 557056 1540096 32768 32768 86016 90112 0x2090c38270e08421c10790813241c82090804e70409e720209027808421e408702409e020908279c320c903279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2122 : run (boxR T) 60 622592 1507328 32768 65536 86016 90112 0x1e0c39e100e1082781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2123 : run (boxR T) 60 720896 1441792 65536 131072 81920 90112 0x1081304e70430e04c139e041c107904c13830e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
