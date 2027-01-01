import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p976 : run (boxS T true true) 60 7372800 884736 294912 294912 16384 24576 0x1030e70409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p977 : run (boxS T true true) 60 7815168 294912 147456 294912 16384 24576 0x1304e0420c39c10830e790c3830e40c39c30e0c39030e7810c381304e70430e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p978 : run (boxS T true true) 60 8110080 294912 147456 294912 16384 24576 0x1304e0420c39c1030e790c3830e4c30e0c3900e7830e10c381304e70c38430e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p979 : run (boxS T true true) 60 7962624 884736 294912 294912 16384 24576 0x1c390107041e70324041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
