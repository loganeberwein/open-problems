import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p231 : run (boxS T true false) 60 3981312 3932160 147456 262144 0 8192 0x30e0c39070c3830e41e04c13830e04c139301304e4e41c1304e01304e4c04c1393907904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p232 : run (boxS T true false) 60 4423680 3407872 294912 262144 0 8192 0x1320824c930e0c8324c8132024c930e41c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p233 : run (boxS T true false) 60 4276224 3801088 147456 131072 0 8192 0x9320824c9304e0c83241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
