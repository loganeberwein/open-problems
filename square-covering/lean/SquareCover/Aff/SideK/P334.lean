import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p953 : run (boxS T true true) 60 6045696 294912 147456 294912 16384 24576 0x1030e7040c39e030e0c39c0c3830e79030e0c079c0c0780701e781041c10780701e7040701e009c0279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p954 : run (boxS T true true) 60 6340608 294912 147456 294912 16384 24576 0x1027040c39e030e0c39c0c3830e79030e0c39c0c3830e78104c138107041e704107041e041c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p955 : run (boxS T true true) 60 6193152 884736 294912 294912 16384 24576 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
