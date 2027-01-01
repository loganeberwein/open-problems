import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1231 : run (boxS T true true) 60 9179136 4386816 36864 36864 20480 22528 0x107041e041c107907041c1078107041e41e041c1078107041e430e04c139c107041e041c10790c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1232 : run (boxS T true true) 60 9252864 4349952 36864 73728 20480 22528 0x1304e041c10790704c138107041e41e041c1078107041e40c39c107041e041c10790304e7904c13813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
