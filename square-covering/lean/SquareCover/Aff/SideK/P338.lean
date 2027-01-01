import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p969 : run (boxS T true true) 60 6045696 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p970 : run (boxS T true true) 60 6340608 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p971 : run (boxS T true true) 60 6782976 3833856 294912 294912 16384 24576 0x1070241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p972 : run (boxS T true true) 60 6635520 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
