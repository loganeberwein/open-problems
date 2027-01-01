import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2902 : run (boxR T) 60 720896 655360 65536 131072 180224 188416 0xe10704e0c39041c3830e70841c832421e0380e40e09c320c390279041c3830e41320c9c107820908270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2903 : run (boxR T) 60 589824 917504 65536 131072 180224 188416 0x210870e0420c9c0790832430e0c39c10c830e7830e04c9070c3841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
