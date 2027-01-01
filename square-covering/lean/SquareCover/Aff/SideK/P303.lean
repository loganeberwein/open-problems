import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p869 : run (boxS T true true) 60 3686400 5013504 147456 294912 24576 32768 0x900e70824209e01078041e4041e041c1079c0721079001e401079c20c908107278041e041c107901078107041e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p870 : run (boxS T true true) 60 3981312 5013504 147456 294912 24576 32768 0x30e041c107901c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p871 : run (boxS T true true) 60 3686400 5603328 147456 294912 24576 32768 0x824209e080e4201079c210879020908278201079038041e7084321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
