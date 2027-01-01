import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p169 : run (boxS T true false) 60 4681728 3866624 36864 65536 16384 18432 0x3830e7030e0c39e030e430e0c39c0c390c3830e7900e409c30e0c3903830e7830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p170 : run (boxS T true false) 60 4644864 3866624 73728 65536 18432 20480 0x41c107810700e41e700e03908270c3830e430e0c39e0c3830e40e0c39c30e0c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
