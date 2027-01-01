import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p980 : run (boxS T true true) 60 7667712 1769472 589824 589824 16384 24576 0x9027041e0240c9c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p981 : run (boxS T true true) 60 8404992 294912 147456 294912 16384 24576 0xc9304e0c832404c39c1030e790830e4c20c393830e0c3901304e70c3832430e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p982 : run (boxS T true true) 60 8699904 294912 147456 294912 16384 24576 0xc3930830e4e0c3830e40c39c30e0c39030e79030e4c0e0c393830e0c39030e70c3830e40c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
