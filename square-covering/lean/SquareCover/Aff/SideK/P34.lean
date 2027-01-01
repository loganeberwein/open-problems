import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p108 : run (boxS T true false) 60 4128768 2621440 589824 524288 49152 57344 0x1304e04c390c8270c83241e04c3830e41c20907904c38130e7041c1381304e43209e0841c13b04c383241c2107830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p109 : run (boxS T true false) 60 1179648 2621440 1179648 524288 57344 65536 0x3084e0c3b0824c382e0c209382c20930e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p110 : run (boxS T true false) 60 2949120 2621440 589824 524288 57344 65536 0x210704e0cb0c38041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p111 : run (boxS T true false) 60 3833856 2621440 294912 524288 57344 65536 0x1304e04c390870c383241e04c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p112 : run (boxS T true false) 60 4423680 2359296 294912 262144 57344 65536 0x320c90704e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
