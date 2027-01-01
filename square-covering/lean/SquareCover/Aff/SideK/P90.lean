import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p279 : run (boxS T true false) 60 7225344 393216 147456 131072 16384 20480 0x10c384c30e1380c380701e7030e01c079e70430e130c384e030e01c079c0c380701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p280 : run (boxS T true false) 60 7225344 393216 147456 131072 20480 24576 0x701e1030e0c3930c3830e4e701c07840c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p281 : run (boxS T true false) 60 7520256 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p282 : run (boxS T true false) 60 7520256 393216 147456 131072 16384 20480 0x10c384c30e1380c380701e7030e01c079e70430e130c384e030e01c079c0c380701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
