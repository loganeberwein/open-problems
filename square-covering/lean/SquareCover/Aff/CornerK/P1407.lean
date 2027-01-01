import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3758 : run (boxR T) 60 1900544 65536 65536 65536 286720 290816 0x70e01c390c3830e409c320c903830e7830e0c3908270430e0c39e70c3830e410c3830e70321e030e0c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3759 : run (boxR T) 60 1867776 65536 32768 65536 290816 294912 0x30e0c390c83240e0c39c10c3830e7810c3830e7030e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
