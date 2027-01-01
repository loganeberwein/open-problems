import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1226 : run (boxS T true true) 60 9400320 4313088 36864 36864 18432 20480 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1227 : run (boxS T true true) 60 9400320 4386816 36864 36864 18432 19456 0x107041e041c107904c1381304e7041c1078107041e41304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1228 : run (boxS T true true) 60 9400320 4386816 36864 36864 19456 20480 0x107041e041c10790c381304e7041c1078107041e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1229 : run (boxS T true true) 60 9216000 4202496 73728 73728 20480 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1230 : run (boxS T true true) 60 9179136 4313088 36864 36864 20480 22528 0x1304e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
