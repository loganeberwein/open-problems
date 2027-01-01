import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1529 : run (boxS T true true) 60 7962624 4423680 294912 294912 8192 16384 0x21080e70e0243201c9c079080e41c1383204c90c81327041e70c380701e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1530 : run (boxS T true true) 60 8552448 2654208 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1531 : run (boxS T true true) 60 8552448 3244032 294912 294912 8192 16384 0x701e041c1079041c1078107041e70c38107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
