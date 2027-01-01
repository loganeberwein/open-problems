import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p126 : run (boxS T true false) 60 4644864 3473408 73728 65536 16384 20480 0x10704e041c1390c8270c83241e041c1381304e41c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p127 : run (boxS T true false) 60 4644864 3604480 73728 65536 16384 18432 0x107041e041c03900e79041c1078107041e700e41c0e0c39087830e0c3903830e70c3830e41e410704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
