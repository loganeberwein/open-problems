import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5239 : run (boxR T) 60 458752 1966080 65536 131072 409600 417792 0x9027080e42039e03830e420c39c30e0c90c3832790241c2039082782039080e70c3832430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5240 : run (boxR T) 60 655360 1310720 131072 262144 409600 417792 0x30e0c3901c1380e70c13830e4070e0c39e0c13830e40e0139c0704e03901c07810701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
