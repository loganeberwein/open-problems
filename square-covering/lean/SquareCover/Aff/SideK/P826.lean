import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2384 : run (boxR T) 60 1245184 1900544 65536 65536 122880 131072 0x70e03241c09390c83270830e4209e08241c1382108704e43204c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2385 : run (boxR T) 60 1245184 2031616 65536 65536 122880 131072 0x1032701e08070409e410830e700c39e0c078240e09c32024c908279c01c9009c07821304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
