import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p170 : run (boxS T true false) 60 2654208 1572864 294912 524288 57344 65536 0x30e0c90c83270824e00209e0079c0e090209c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p171 : run (boxS T true false) 60 3244032 1572864 294912 524288 57344 65536 0x70e01c39e00e039c2090c8327803870824209e430e0c3903270e0c3830e4320c9c20939c13204c907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
