import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p152 : run (boxS T true false) 60 4534272 3702784 36864 32768 18432 20480 0x203900e70c3830e4320c9e0c3830e430e0c39c30e0c390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p153 : run (boxS T true false) 60 4534272 3768320 36864 32768 18432 20480 0x30e0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p154 : run (boxS T true false) 60 4460544 3833856 36864 32768 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
