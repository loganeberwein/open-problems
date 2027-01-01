import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p538 : run (boxS T true false) 60 4792320 3866624 73728 65536 16384 18432 0x701e041c1079041c1078107041e701c07803900e7030e40e0c39e4107041e041c20c3900e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p539 : run (boxS T true false) 60 4792320 3866624 73728 65536 18432 20480 0x41c1078107041e70107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p540 : run (boxS T true false) 60 4939776 3735552 73728 65536 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
