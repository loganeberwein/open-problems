import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p263 : run (boxS T true false) 60 3833856 3407872 294912 262144 8192 16384 0x30e0c390270c3830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p264 : run (boxS T true false) 60 3833856 3932160 294912 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e7904c10781304e7030e0c39c0c382780c830e7020c39e4107041e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p265 : run (boxS T true false) 60 4423680 3407872 294912 262144 8192 16384 0x30e0c390704e0c380704e4c390c830e70c3830e40c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
