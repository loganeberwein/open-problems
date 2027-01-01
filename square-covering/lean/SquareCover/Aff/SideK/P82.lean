import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p243 : run (boxS T true false) 60 4276224 3407872 147456 262144 49152 57344 0x30e04c39c0c827801c390c38327030e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p244 : run (boxS T true false) 60 4571136 3276800 147456 131072 49152 53248 0x701e04c139c0c38130e790c3830e41c209078320c907041e700c82701e410704e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p245 : run (boxS T true false) 60 4571136 3276800 147456 131072 53248 57344 0x30e0c9c07830e0c390c870c83241e700701e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p246 : run (boxS T true false) 60 4571136 3538944 147456 131072 49152 57344 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p247 : run (boxS T true false) 60 4423680 3932160 294912 262144 49152 57344 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
