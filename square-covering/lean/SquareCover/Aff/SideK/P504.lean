import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1455 : run (boxS T true true) 60 5308416 1179648 589824 1179648 40960 49152 0x20430e0c39c10c3830e78101c0780701e7040701e01c079ec10c3830e7030e0c39e040701e01c079c101c07807009e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1456 : run (boxS T true true) 60 6488064 1179648 589824 1179648 40960 49152 0x2040c39c1030e7810c3830e70430e0c139ec1030e70430e0c39e0430e04c139c10c078107041e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
