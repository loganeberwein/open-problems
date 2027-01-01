import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p716 : run (boxS T true true) 60 3981312 4276224 147456 147456 16384 20480 0xc90070e70209082782007908041e708421e40824209e038041e40e0139c210c879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p717 : run (boxS T true true) 60 3981312 4276224 147456 147456 20480 24576 0x107002780824209e402409e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p718 : run (boxS T true true) 60 3981312 4571136 147456 147456 16384 24576 0x10700824209e4020908279e041c0824209e02409c20908279020908278209080e7082421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
