import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p121 : run (boxS T true false) 60 3244032 3670016 294912 524288 16384 24576 0x30e4c0c39381304e700c393030e4e04c139e030e40c39c0c39030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p122 : run (boxS T true false) 60 3833856 3670016 294912 524288 16384 24576 0x70e41320c9c0c39078070e041c1390c870c8241e700c3907030e4e04c139e041c138130e409c20c3900e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
