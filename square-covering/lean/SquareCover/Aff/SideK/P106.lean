import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p324 : run (boxS T true false) 60 7225344 786432 147456 262144 32768 40960 0x380e70824320c9e00e039c2090c832790824320c9c321381324c30e13813204c90c380701e7030e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p325 : run (boxS T true false) 60 7520256 786432 147456 262144 32768 40960 0x320c904c3030e0c39e01c0380e79380c0e093800e708240c39e70c03827830209e430e0c3930e0c3830e41c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
