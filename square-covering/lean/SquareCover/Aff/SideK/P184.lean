import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p535 : run (boxS T true false) 60 5234688 3538944 73728 131072 20480 24576 0x107041e041c039079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p536 : run (boxS T true false) 60 4792320 3735552 73728 65536 16384 18432 0x107041e041c1079041c1078107041e7041c10781070241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p537 : run (boxS T true false) 60 4792320 3735552 73728 65536 18432 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
