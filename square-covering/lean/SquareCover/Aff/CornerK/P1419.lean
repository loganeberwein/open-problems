import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3787 : run (boxR T) 60 196608 1638400 65536 65536 290816 294912 0x30e0c390c3830e70c3830209e408270824209e0209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3788 : run (boxR T) 60 196608 1769472 65536 65536 286720 294912 0x1070e041c390c3830e70c3830e430e0c39e041c3810704e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
