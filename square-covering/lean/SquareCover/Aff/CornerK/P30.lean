import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p84 : run (boxS T true false) 60 3096576 786432 147456 262144 0 8192 0x20c90827084e0c3830e41c1390c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p85 : run (boxS T true false) 60 3391488 786432 147456 262144 0 8192 0xc380e7080e4320c39e040e039c0e0390c3830e790c3830e4320c9c320c93830e0c390c83270c84e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p86 : run (boxS T true false) 60 3686400 131072 147456 131072 0 8192 0x10c3830e70430e0c39e0c3830e40701e00c39c030e79c30e0c3901c078030e700c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
