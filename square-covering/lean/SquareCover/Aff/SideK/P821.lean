import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2370 : run (boxR T) 60 1310720 262144 262144 262144 122880 131072 0x20209c0827b0c13803830e7030e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2371 : run (boxR T) 60 1310720 786432 262144 262144 122880 131072 0x1070e0321c38430e04c139c10c381304e7b00e4c0e0c390827810c3830e70430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2372 : run (boxR T) 60 1835008 262144 262144 262144 122880 131072 0x10790041e70e0383041e401079c0902704e04c3907b041c3830e0c39070c3830e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
