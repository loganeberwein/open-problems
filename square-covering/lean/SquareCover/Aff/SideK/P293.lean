import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p844 : run (boxS T true true) 60 3686400 8552448 147456 294912 16384 24576 0x790041e708324201c9e01078107041e4041e041c1079c1079004e409c2090827804e08241c21079038107041e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p845 : run (boxS T true true) 60 3981312 8404992 147456 147456 16384 24576 0x824209e013204c908279013804e704e0c13204c908278020908279013804e704c810724209e4041e08241c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p846 : run (boxS T true true) 60 3907584 8699904 73728 147456 16384 20480 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
