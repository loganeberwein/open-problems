import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p481 : run (boxS T true false) 60 6782976 2621440 294912 524288 49152 57344 0x107041e041c10790c138304e7041c1078107041e4107041e041c1079e0c3830e430e0c39c304e0c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p482 : run (boxS T true false) 60 7372800 2621440 294912 524288 49152 57344 0x30e0c390c3830e70c138304e430e0c39e0c3830e40e039c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p483 : run (boxS T true false) 60 7962624 2621440 294912 524288 49152 57344 0x30e0c39080e70c3830e430e0c39e041c0e039027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
