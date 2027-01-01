import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2131 : run (boxR T) 60 1474560 819200 32768 32768 81920 86016 0x301e0c3904c213813041e704321c8304321e413201079070e0409c1072104c8041e79e0840701e0c39c2101c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2132 : run (boxR T) 60 1474560 884736 32768 32768 81920 86016 0x7010721e0c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2133 : run (boxR T) 60 1540096 851968 32768 65536 81920 86016 0x701e0c390c382430e0c39c30e090c138304e7810c380e704301e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
