import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p960 : run (boxS T true true) 60 5308416 2949120 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p961 : run (boxS T true true) 60 5013504 3833856 294912 294912 16384 24576 0x30e04c1390704c1381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p962 : run (boxS T true true) 60 4866048 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p963 : run (boxS T true true) 60 5160960 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p964 : run (boxS T true true) 60 5603328 3833856 294912 294912 16384 24576 0x4c139070381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
