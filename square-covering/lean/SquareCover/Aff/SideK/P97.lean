import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p298 : run (boxS T true false) 60 5013504 786432 294912 262144 24576 32768 0x701e1c01c0787830e7001c078700701e1e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p299 : run (boxS T true false) 60 5455872 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p300 : run (boxS T true false) 60 5750784 262144 147456 262144 24576 32768 0x4c139301304e4e04c138030e700c39e4c1304e00c39c030e79393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p301 : run (boxS T true false) 60 5603328 786432 294912 262144 24576 32768 0x701e1c01c0787830e7001c078700701e1e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
