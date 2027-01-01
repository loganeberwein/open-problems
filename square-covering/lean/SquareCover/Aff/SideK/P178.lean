import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p520 : run (boxS T true false) 60 4939776 3604480 73728 65536 18432 20480 0x3041e04c10790c38304e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p521 : run (boxS T true false) 60 4792320 3473408 73728 65536 20480 24576 0x30e0c390c3830e704c1078107041e4304e0c139e0c13813041e430e0c39c107041e041c10790c13810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
