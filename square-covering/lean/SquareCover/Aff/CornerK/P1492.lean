import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3967 : run (boxR T) 60 327680 917504 65536 131072 303104 311296 0x107041e041c39041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3968 : run (boxR T) 60 458752 917504 65536 131072 303104 311296 0xe0390c3830e70c8324209e0380e430e0c39c320c9082790c3832430e0c39c20908278320c90c83270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3969 : run (boxR T) 60 655360 131072 131072 131072 303104 311296 0x2090827041e08241c107904c1078107041e7041c107810704e41070e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
