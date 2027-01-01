import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1141 : run (boxS T true true) 60 4128768 589824 589824 589824 8192 16384 0x10702409e04107041e041c1079c09041c10781070409e7b0824209c107820904c381027041e70430e041c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1142 : run (boxS T true true) 60 4128768 1769472 589824 589824 8192 16384 0x107082409e041c09027b0824209c10782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
