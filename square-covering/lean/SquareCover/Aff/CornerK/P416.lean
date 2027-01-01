import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1132 : run (boxS T true true) 60 4276224 4423680 147456 294912 0 8192 0x824209e041c0e0107908041e79040c9c0e039038041e7810c38107041e708041e4302409e041c20c9083279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1133 : run (boxS T true true) 60 4571136 4423680 147456 294912 0 8192 0x41c1079040c39c1030e7810c38107041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
