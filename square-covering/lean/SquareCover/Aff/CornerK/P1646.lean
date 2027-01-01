import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4361 : run (boxR T) 60 1769472 131072 65536 131072 327680 335872 0x30e0c3903830e70430e0c39e0c82430e04c39c10c383279041c0e0390782090270c3830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4362 : run (boxR T) 60 1703936 393216 131072 131072 327680 335872 0x30e01c39041c07810701e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
