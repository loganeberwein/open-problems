import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3341 : run (boxR T) 60 393216 917504 131072 131072 253952 262144 0x320c908270824209e024c820902724209c2090790824209c1078209087041e708241c20907810704e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3342 : run (boxR T) 60 655360 131072 131072 131072 253952 262144 0x1070c80e42039e0c1079041c2108783041e702409c10780e0908270832420c9e409027041e08421c20c908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
