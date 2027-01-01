import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1560 : run (boxS T true true) 60 7815168 5013504 147456 294912 16384 24576 0x10721041c87041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1561 : run (boxS T true true) 60 8110080 4866048 147456 147456 16384 24576 0x9027010780702409e4041e041c090279e0824201079c107084e0824209c90409c82090827279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1562 : run (boxS T true true) 60 8110080 5160960 147456 147456 16384 24576 0x102708041e401e01079e0824209c10708421e02409c9041c2108782090827279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
