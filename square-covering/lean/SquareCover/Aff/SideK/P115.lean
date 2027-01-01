import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p349 : run (boxS T true false) 60 7372800 1310720 294912 262144 16384 24576 0x30e041c10790c38107041e70c138107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p350 : run (boxS T true false) 60 7372800 1835008 294912 262144 16384 24576 0x304e041c10790c38107041e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p351 : run (boxS T true false) 60 7962624 1572864 294912 524288 16384 24576 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e04c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
