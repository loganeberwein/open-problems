import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p734 : run (boxS T true true) 60 4276224 294912 147456 294912 24576 32768 0x1304e0430e0c39c10c3830e79030e0c39c0c38301e7801c0780701e700701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p735 : run (boxS T true true) 60 4571136 294912 147456 294912 24576 32768 0x1304e040c39c10830e79030e0c39c0c3830e7801c0780701e700701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p736 : run (boxS T true true) 60 4423680 884736 294912 294912 24576 32768 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p737 : run (boxS T true true) 60 4128768 1769472 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p738 : run (boxS T true true) 60 2949120 2949120 589824 589824 24576 32768 0x232 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
