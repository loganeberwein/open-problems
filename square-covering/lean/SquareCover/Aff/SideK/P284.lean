import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p822 : run (boxS T true true) 60 4276224 5455872 147456 147456 16384 24576 0x10701078041e4041e01079e041c0824209e0209082790209082780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p823 : run (boxS T true true) 60 4276224 5750784 147456 147456 16384 24576 0x1070078041e4041e01079e041c02409e02090827900902780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p824 : run (boxS T true true) 60 4571136 5603328 147456 294912 16384 24576 0x107041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
