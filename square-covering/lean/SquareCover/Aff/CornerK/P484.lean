import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1289 : run (boxS T true true) 60 3833856 7667712 294912 589824 8192 16384 0x107041e02409c090279041c10780902702409e7041c8410721e041c10780902702409e4107041e02409c090279c1072107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1290 : run (boxS T true true) 60 4423680 7667712 294912 589824 8192 16384 0x107002409e40090279e041c009082790380824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1291 : run (boxS T true true) 60 3686400 8552448 147456 294912 8192 16384 0x21087210841c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
