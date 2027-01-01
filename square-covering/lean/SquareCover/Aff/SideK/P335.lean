import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p956 : run (boxS T true true) 60 6635520 294912 147456 294912 16384 24576 0x10270409e030e0c39c0c3830e79030e0c39c0c3830e78104c1381304e7041304e04c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p957 : run (boxS T true true) 60 6930432 294912 147456 294912 16384 24576 0x107041e030e0c39c0c3830e79030e0c39c0c3830e78104c1381304e7041304e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p958 : run (boxS T true true) 60 6782976 884736 294912 294912 16384 24576 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p959 : run (boxS T true true) 60 6488064 1769472 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
