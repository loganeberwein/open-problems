import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2719 : run (boxR T) 60 655360 262144 131072 262144 425984 434176 0x301e08243210c3830e700870e01c39e030e0c9c0380e79c0209e0082790c3830e4320c39c3209380e090c38327082409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2720 : run (boxR T) 60 917504 262144 131072 262144 425984 434176 0xc0783270e0c10783041e420139c210827021e0209c90824c209082782090270824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2721 : run (boxR T) 60 786432 786432 262144 262144 425984 434176 0xb082e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
