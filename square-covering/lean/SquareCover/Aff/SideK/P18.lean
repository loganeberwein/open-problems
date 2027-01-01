import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p62 : run (boxS T true false) 60 3981312 786432 147456 262144 24576 32768 0x721c00e0079c30e0390c3830e78007801e70380e430e0c39e7830038430e0c39e00c3830e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p63 : run (boxS T true false) 60 4276224 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p64 : run (boxS T true false) 60 4571136 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
