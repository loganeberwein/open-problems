import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p815 : run (boxS T true true) 60 3981312 4866048 147456 147456 16384 24576 0x107002409e40090279e041c0824209e02409c20908279020908278090270824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p816 : run (boxS T true true) 60 3981312 5160960 147456 147456 16384 24576 0x107040090279e041c0824209e0209082790209082780270824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
