import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2121 : run (boxR T) 60 655360 655360 131072 131072 81920 90112 0xe1038270c830e4320c9e030e039041c078041e7908241c0907810870c38304e4209e7080c93240e04c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2122 : run (boxR T) 60 655360 917504 131072 131072 81920 90112 0x824209e01087901c209082780842039e7082409c8209082724082420c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2123 : run (boxR T) 60 917504 786432 131072 262144 81920 90112 0x4c907041e0c3830e41c3209027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
