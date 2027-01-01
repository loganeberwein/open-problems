import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1314 : run (boxS T true true) 60 3981312 9142272 147456 294912 16384 24576 0x107901078041e70824209e038240e09c901078041e4041e01079c2108780e09082727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1315 : run (boxS T true true) 60 4423680 8847360 294912 589824 16384 24576 0x107041e040c39c1030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1316 : run (boxS T true true) 60 589824 5898240 589824 1179648 24576 32768 0x3041e0c107b041c0e01079038041e7810703804e42039ee0c1078107041ec107080e4209e041c0907bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
