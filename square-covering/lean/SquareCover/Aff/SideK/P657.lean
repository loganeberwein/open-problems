import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1890 : run (boxS T true true) 60 9142272 6193152 294912 294912 49152 57344 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1891 : run (boxS T true true) 60 9142272 6782976 294912 294912 49152 57344 0x301e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1892 : run (boxS T true true) 60 7667712 7667712 589824 589824 49152 57344 0x30e03b041c2039078130409ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
