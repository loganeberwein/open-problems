import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5335 : run (boxR T) 60 196608 917504 65536 131072 425984 434176 0x320c90c380e70824320c9e080e41c2090c80e7908241c30e03903830e782100e7082430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5336 : run (boxR T) 60 393216 786432 131072 262144 425984 434176 0x30e0c1390c3830e703824c3209087810708241e430e0c0939e0c3830e430e0c39c30e0c390c07807041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
