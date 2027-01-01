import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p560 : run (boxS T true false) 60 5382144 3538944 73728 131072 16384 20480 0x10700e41e03830e420c39c30e0c390c3830e79041c10780c39030e70c3830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p561 : run (boxS T true false) 60 5529600 3538944 73728 131072 16384 20480 0x107041e041c0c3900e79041c10781070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p562 : run (boxS T true false) 60 5455872 3538944 147456 131072 20480 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
