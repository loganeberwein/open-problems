import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p566 : run (boxS T true false) 60 5750784 3538944 147456 131072 20480 24576 0x107041e041c107904c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p567 : run (boxS T true false) 60 5382144 3801088 73728 131072 16384 20480 0xe700e0c39e0c3830e430e0c39c30e0c390c3830e790241c20c3900e7830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
