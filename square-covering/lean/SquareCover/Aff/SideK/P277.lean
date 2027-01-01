import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p804 : run (boxS T true true) 60 1474560 8847360 294912 589824 16384 24576 0x900701e702401c39e0107041e42041c1079c041c107908107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p805 : run (boxS T true true) 60 2064384 8847360 294912 589824 16384 24576 0xc390107041e702401c079e0107041e42041c1079c041c107908107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p806 : run (boxS T true true) 60 2654208 5013504 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
