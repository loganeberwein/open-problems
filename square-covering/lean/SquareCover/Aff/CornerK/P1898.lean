import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5018 : run (boxR T) 60 262144 1835008 262144 262144 385024 393216 0x320c390c3830e708243209e03824209c32090827b0824209c2090827820908270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5019 : run (boxR T) 60 655360 1310720 131072 262144 385024 393216 0x1070e0c3904c3830e70c830e430e0c39e0c380701e410c87041e0409c10279c30e01c079041c07810270409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
