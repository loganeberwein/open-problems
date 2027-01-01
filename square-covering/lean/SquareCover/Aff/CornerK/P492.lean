import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1312 : run (boxS T true true) 60 3833856 8552448 294912 294912 16384 24576 0x41e01079010780e720807242041c9c90824209c82024c908270e702409c2090827820908272409070241e08241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1313 : run (boxS T true true) 60 3686400 9142272 147456 294912 16384 24576 0x41e0824209c10879009c0908278209082708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
