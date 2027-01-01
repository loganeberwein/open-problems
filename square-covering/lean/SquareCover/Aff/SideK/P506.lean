import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1459 : run (boxS T true true) 60 8847360 1179648 589824 1179648 40960 49152 0x107041e01c107b041c8108701ee0c3830e41c30e0c3907830e0c39070c3830e41ec320c390704e0c830e41c0e0c393bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1460 : run (boxS T true true) 60 7667712 3538944 589824 1179648 40960 49152 0x90708041e420139e0c13b041c821087241321c10782132e082c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1461 : run (boxS T true true) 60 8847360 2949120 589824 589824 40960 49152 0x107041e041c107b0241c81072e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1462 : run (boxS T true true) 60 8552448 3833856 294912 294912 40960 49152 0x21072041c139082704e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
