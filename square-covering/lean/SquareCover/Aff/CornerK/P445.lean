import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1198 : run (boxS T true true) 60 294912 7372800 294912 294912 0 8192 0x30e041c107908107041e70c10781070041e401079e43041e041c010790041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1199 : run (boxS T true true) 60 294912 7962624 294912 294912 0 8192 0x107041e041c10790c138107041e7041c10781070041e401079e4107041e041c010790041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
