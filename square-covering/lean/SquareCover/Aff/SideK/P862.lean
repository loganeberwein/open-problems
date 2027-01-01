import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2496 : run (boxR T) 60 1179648 1441792 131072 131072 163840 172032 0x10c380700e0c0c879e700301e7030e0c9e008721c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2497 : run (boxR T) 60 1441792 1310720 131072 262144 163840 172032 0x903830e704301e01c39e0324209c0907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2498 : run (boxR T) 60 1310720 1835008 262144 262144 163840 172032 0x203b04c13832e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2499 : run (boxR T) 60 1835008 1572864 262144 524288 163840 172032 0xc3b082e0c0780c07901382703807021e40907024e0c139ec027009e080701e41320c9c201c0790827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
