import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1774 : run (boxS T true true) 60 7962624 7667712 294912 589824 24576 32768 0x90270138107082409e4041e041c090279e02409c041e041c09027901078107082421e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1775 : run (boxS T true true) 60 7225344 8552448 147456 294912 24576 32768 0x10c3830e70430e0c39e041c107904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
