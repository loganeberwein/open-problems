import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p965 : run (boxS T true true) 60 5455872 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p966 : run (boxS T true true) 60 5750784 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c107801c07901304e700701e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p967 : run (boxS T true true) 60 6488064 2949120 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p968 : run (boxS T true true) 60 6193152 3833856 294912 294912 16384 24576 0xc39070304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
