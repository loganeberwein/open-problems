import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3163 : run (boxR T) 60 983040 131072 65536 131072 229376 237568 0x9e039038080e409e70824c80272409e08240870843209e0c08279c08720c90790824c3832082409c9070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3164 : run (boxR T) 60 917504 393216 131072 131072 229376 237568 0x30e0c390c2090c380e78308240e09e708240e039c320c9078209038270c824e4320c9070e0c824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
