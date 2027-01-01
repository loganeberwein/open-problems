import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1056 : run (boxS T true true) 60 8736768 4313088 36864 36864 22528 24576 0x1304e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1057 : run (boxS T true true) 60 8736768 4386816 36864 36864 22528 24576 0x107041e041c107907041c1078107041e41e041c1078107041e430e04c139c107041e041c10790c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1058 : run (boxS T true true) 60 8810496 4349952 36864 73728 22528 24576 0x1304e041c10790704c1078107041e41e041c1078107041e40c39c107041e041c10790830e7904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
