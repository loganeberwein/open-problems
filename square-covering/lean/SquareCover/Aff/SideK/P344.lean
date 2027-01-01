import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p990 : run (boxS T true true) 60 7372800 4423680 294912 294912 16384 24576 0x107041e040c39c1030e79041c107801c0790700701e41e7041c10781030e7040c39e4107041e00701e41c01c079079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p991 : run (boxS T true true) 60 7962624 3833856 294912 294912 16384 24576 0x4e04c2090790827041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p992 : run (boxS T true true) 60 7815168 4423680 147456 294912 16384 24576 0x107041e0240c39c09030e79041c1078041c10790700701e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
