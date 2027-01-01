import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1923 : run (boxS T true true) 60 9142272 6782976 294912 294912 57344 65536 0x30e0c39041c1078107041e70c3830e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1924 : run (boxS T true true) 60 7667712 8257536 589824 1179648 57344 65536 0x107041e04c13b041c1078107041ee0382c13041e0c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1925 : run (boxS T true true) 60 8847360 8257536 589824 1179648 57344 65536 0x107041e041c107b041c107810704ee041c10781070409ec1072041cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1926 : run (boxR T) 60 131072 131072 131072 131072 65536 73728 0x3210c830e70c8130e409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
