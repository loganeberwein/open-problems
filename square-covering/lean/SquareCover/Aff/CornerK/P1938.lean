import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5124 : run (boxR T) 60 393216 131072 131072 131072 401408 409600 0x32090c383270421e0421c390c3830e4102701e01c39c32090c82783210c8327084209e7041c10780701e421070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5125 : run (boxR T) 60 393216 393216 131072 131072 401408 409600 0x130e090870841e041c10790421c10781070e70841c2090781304e4301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
