import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2153 : run (boxR T) 60 655360 262144 131072 262144 90112 98304 0x241c901c0780701e703804e40701e01c9e01304e401c9c1304e04c13908301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2154 : run (boxR T) 60 917504 262144 131072 262144 90112 98304 0x104c107821301e7041c107808241e4108270409e01c108279e00784304209e0c39c1072041c107904209c38108270409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
