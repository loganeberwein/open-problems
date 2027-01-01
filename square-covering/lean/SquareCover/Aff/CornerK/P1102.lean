import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2954 : run (boxR T) 60 917504 655360 131072 131072 188416 196608 0x30e04c1390c380e70c10781070824209e430c087801e4041e039e041c2090380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2955 : run (boxR T) 60 917504 917504 131072 131072 188416 196608 0x1304e041c00e79038304e7009c103832781038327024209e430241e080e41c304e04c027908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2956 : run (boxR T) 60 1310720 262144 262144 262144 188416 196608 0x209087082421e043209c3b0841c21078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
