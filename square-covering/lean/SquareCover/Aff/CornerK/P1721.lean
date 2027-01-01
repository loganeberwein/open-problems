import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4552 : run (boxR T) 60 131072 1966080 131072 131072 344064 352256 0x107041e041c1079041c10781027041e7041c38107041e410701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4553 : run (boxR T) 60 327680 1703936 65536 131072 344064 352256 0x20908327024209e0830e430e0c9c20c90c382790c38324209c32090827820908708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
