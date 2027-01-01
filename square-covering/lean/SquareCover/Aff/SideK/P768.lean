import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2221 : run (boxR T) 60 917504 1966080 131072 131072 90112 98304 0x20079041c804e704e082401e09c3209010727904c81072408409c9c38041e0079041c80421e704e708324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2222 : run (boxR T) 60 1179648 1310720 131072 262144 90112 98304 0x24c093908708241c0c902781070824c0c9078070c82420139e420139e43204c209079e04209c2013901c827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
