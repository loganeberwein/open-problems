import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p455 : run (boxS T true false) 60 4866048 2883584 147456 262144 40960 49152 0x107041e041c107904c38130e704c1381304e43209e041c1078107041e430e0c9c130e04c39079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p456 : run (boxS T true false) 60 5160960 2752512 147456 131072 40960 49152 0x30e0c390c383270c3830e41e0c3830e4209c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
