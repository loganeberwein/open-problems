import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3519 : run (boxR T) 60 1441792 1835008 131072 262144 262144 270336 0x30e0c390c3830e70c382413041e0c079e041c04e0139027b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3520 : run (boxR T) 60 1835008 1310720 262144 262144 262144 270336 0x210827084209e0c3830e40701e0c39c30e0c3901c07830e7b084209c10827830e0c901c3830e70c382430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3521 : run (boxR T) 60 1835008 1835008 262144 262144 262144 270336 0x2108270241e082421c107b03824c30e0c3900e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
