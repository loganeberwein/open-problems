import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4973 : run (boxR T) 60 393216 655360 131072 131072 385024 393216 0x2130841e041c10790c383041e7084209c21087810827041e42093041e08241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4974 : run (boxR T) 60 327680 917504 65536 131072 385024 393216 0x107041e024209c108279082421c0908781070421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4975 : run (boxR T) 60 458752 917504 65536 131072 385024 393216 0x108270409e082420c39c2090830e790832430e0c39c2090878108704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
