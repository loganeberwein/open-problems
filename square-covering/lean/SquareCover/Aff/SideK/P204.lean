import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p593 : run (boxS T true false) 60 8699904 3538944 147456 131072 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c38107041e430e041c1079c304e041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p594 : run (boxS T true false) 60 8404992 3932160 147456 262144 16384 24576 0x701e4320c9c0c39078070e0c3830e41c0c939041c381070e70c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
