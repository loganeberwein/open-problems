import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3873 : run (boxR T) 60 1638400 131072 65536 131072 294912 303104 0x2108270824209e041c108790382430e0c39c30e090c3830e782090c38327084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3874 : run (boxR T) 60 1769472 65536 65536 65536 294912 299008 0x30e0c390430e0c39c0c87810c3832701e70c824070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3875 : run (boxR T) 60 1769472 65536 65536 65536 299008 303104 0x70e0c390c83240e039c10c3830e7810c3830e70430e0c9e70c383240c870e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
