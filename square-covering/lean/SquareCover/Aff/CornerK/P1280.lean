import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3428 : run (boxR T) 60 131072 917504 131072 131072 262144 270336 0x2108708421e041c10790841c21078107041e7041c1078130e41070409e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3429 : run (boxR T) 60 393216 655360 131072 131072 262144 270336 0x10704e08241c1390c3830e70c381304e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3430 : run (boxR T) 60 327680 917504 65536 131072 262144 270336 0x320c90c82704209e0c832421c2090790241c209078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
