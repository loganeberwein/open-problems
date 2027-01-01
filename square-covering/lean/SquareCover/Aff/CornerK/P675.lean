import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1799 : run (boxS T true true) 60 7667712 7667712 589824 589824 24576 32768 0x907038304e409e041c09027b04c8421c138210701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1800 : run (boxS T true true) 60 7372800 8847360 294912 589824 24576 32768 0x20908272041c8410721c90107824041e041c9c87041e010781072432041c9c8420902721c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
