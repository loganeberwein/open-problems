import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p226 : run (boxS T true false) 60 3244032 3407872 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p227 : run (boxS T true false) 60 3096576 3932160 147456 262144 0 8192 0x30e0c39070c3830e41e04c13804c13930324e41c1304e04c13907904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p228 : run (boxS T true false) 60 3391488 3932160 147456 262144 0 8192 0x30e0c39070c3830e41e04c13804c139301304e4e41c1304e01304e4c04c1393907904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
