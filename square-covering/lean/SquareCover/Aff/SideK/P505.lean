import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1457 : run (boxS T true true) 60 5898240 3538944 1179648 1179648 40960 49152 0x107041e03b041c107830ee0b041c10781304ec107041e04c13b80ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1458 : run (boxS T true true) 60 7667712 1179648 589824 1179648 40960 49152 0x20b0e04c13830e0c3900e70c3830e40c39ec130409e0c3832430e0c39c3210c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
