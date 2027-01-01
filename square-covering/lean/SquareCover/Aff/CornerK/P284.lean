import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p775 : run (boxS T true false) 60 6045696 2359296 147456 262144 8192 16384 0x82708242039e0430e039c30e0c390c3830e79080e4209c2039087830e0c390c3830e70c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p776 : run (boxS T true false) 60 6340608 2359296 147456 262144 8192 16384 0x30e041c10790209c209080e7810380e70380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p777 : run (boxS T true false) 60 6193152 2883584 294912 262144 8192 16384 0x30e041c10790c38107041e70c38107041e43021e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
