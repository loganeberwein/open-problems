import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3391 : run (boxR T) 60 65536 1703936 65536 131072 253952 262144 0x9320824c9082708241e041c810724209c209087908241c1078209087041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3392 : run (boxR T) 60 196608 1638400 65536 65536 253952 258048 0x1070824209e041c1079082421c1382107041e7041c810724209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3393 : run (boxR T) 60 196608 1638400 65536 65536 258048 262144 0x20908270824209e0421c209082790824209c382090827084e70c821324209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
