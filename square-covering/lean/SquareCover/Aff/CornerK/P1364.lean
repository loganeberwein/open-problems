import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3648 : run (boxR T) 60 1900544 65536 65536 65536 278528 282624 0x30e0c39030e0c39c0c8780c383270e7082430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3649 : run (boxR T) 60 1900544 65536 65536 65536 282624 286720 0x30e0c390c83240e039c10c3830e7810380e7030e0c9e70c383240c870e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3650 : run (boxR T) 60 1900544 196608 65536 65536 278528 286720 0x1082704209e04209c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
