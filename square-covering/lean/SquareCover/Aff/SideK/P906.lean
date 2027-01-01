import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2628 : run (boxR T) 60 524288 1572864 524288 524288 335872 344064 0x10701e0c3b01c13830ee0c382c23b0c382c30e0b8200827b009c209082780e039038270c8324eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2629 : run (boxR T) 60 1572864 1572864 524288 524288 335872 344064 0x7041e0c1027b0c381070ee01c0902781070241ec1070e041c3bb01c1078130ec13041e0c3b820cb03832ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
