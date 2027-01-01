import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1257 : run (boxS T true true) 60 4571136 7962624 147456 294912 0 8192 0x107041e4041c1079c041c10790107041e79004c107900e70107041e404c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1258 : run (boxS T true true) 60 3686400 8552448 147456 294912 0 8192 0x107041e041c1079040c39c1030e7801c07904c13830e04c13930c381304e4e700701e4130e0c381304e4c30e04c13939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
