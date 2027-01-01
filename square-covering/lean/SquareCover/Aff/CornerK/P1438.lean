import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3835 : run (boxR T) 60 1769472 1441792 65536 131072 286720 294912 0x2090c827084209e041c10790c3832430e0c39c30e090830e782090c3827084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3836 : run (boxR T) 60 1966080 1179648 131072 131072 286720 294912 0x3907083241e0c1380701e420c9c130e01c3902790c38130e7024c093830e0c390270c830e409e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
