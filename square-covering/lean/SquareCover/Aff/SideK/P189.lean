import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p550 : run (boxS T true false) 60 5087232 3735552 73728 65536 16384 18432 0x13041e041c10790c138107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p551 : run (boxS T true false) 60 5087232 3735552 73728 65536 18432 20480 0x30e0c1390c3830e704c1078107041e4304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p552 : run (boxS T true false) 60 5087232 3866624 73728 65536 16384 20480 0x4c1078107041e70107041e041c1079e01c078107041e4107041e041c1079c0701e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
