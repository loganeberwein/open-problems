import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1702 : run (boxS T true true) 60 5013504 5308416 294912 589824 24576 32768 0x1c07908107041e700701e42041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1703 : run (boxS T true true) 60 5603328 5308416 294912 589824 24576 32768 0x1c07908107041e700701e42041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
