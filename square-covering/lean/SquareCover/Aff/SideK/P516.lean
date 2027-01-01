import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1492 : run (boxS T true true) 60 9363456 4571136 73728 147456 45056 49152 0x30e0c39070c3830e41e0c3830e420c39c30e0c0790c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1493 : run (boxS T true true) 60 5308416 1179648 589824 1179648 49152 57344 0x204c1380c380701e7030e01c079ec1030e7040c39e040701e01c079c101c0780701e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1494 : run (boxS T true true) 60 6488064 1179648 589824 1179648 49152 57344 0x1c07b204c13830e10c3830e7030e0c39ec1304e030e0c39c0c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
