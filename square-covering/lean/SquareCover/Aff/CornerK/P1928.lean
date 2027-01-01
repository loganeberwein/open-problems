import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5099 : run (boxR T) 60 262144 1835008 262144 262144 393216 401408 0x30e0c9009c381070e70824209e0824209c1078130e4304e09c320c390c3830e7b0824209c09082782090c8270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5100 : run (boxR T) 60 655360 1179648 131072 131072 393216 401408 0x107041e08421c390824209c108278210830e7021e70c3830e430e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
