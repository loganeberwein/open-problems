import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3483 : run (boxR T) 60 65536 1703936 65536 131072 262144 270336 0x20908270e0824c390c83270c824209e0824c383243209c209082790824209c1078209087041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3484 : run (boxR T) 60 196608 1638400 65536 65536 262144 266240 0x20908270824209e0824209c209082790824209c3820908270e7084c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
