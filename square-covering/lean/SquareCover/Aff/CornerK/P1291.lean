import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3460 : run (boxR T) 60 1441792 917504 131072 131072 262144 270336 0x30e0c390c38409c32102780701e70c383242102708409e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3461 : run (boxR T) 60 1703936 262144 131072 262144 262144 270336 0x20908270824209e01c3830e41087041e041c1079c30e0c9041c0780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3462 : run (boxR T) 60 1900544 131072 65536 131072 262144 270336 0x10701e01c07908430e0c9c1082781082704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
