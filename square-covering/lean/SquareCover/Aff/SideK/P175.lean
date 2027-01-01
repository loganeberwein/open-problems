import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p513 : run (boxS T true false) 60 4939776 3276800 73728 131072 20480 24576 0x10703830e4039e0c3830e40e0c39c30e0c390c3830e79041c0907820c390270c83241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p514 : run (boxS T true false) 60 4792320 3473408 73728 65536 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e410704e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p515 : run (boxS T true false) 60 4792320 3473408 73728 65536 18432 20480 0x107041e041c10790c1078107041e7041c1078107041e410704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
