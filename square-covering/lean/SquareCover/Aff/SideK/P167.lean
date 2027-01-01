import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p492 : run (boxS T true false) 60 5160960 2752512 147456 131072 57344 61440 0x107041e04c10790c13830e7041c107810704e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p493 : run (boxS T true false) 60 5160960 2752512 147456 131072 61440 65536 0x107041e041c1079041c107813041e7041c21078107041e41304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p494 : run (boxS T true false) 60 5160960 3014656 147456 131072 57344 61440 0x107041e041c1079041c1078107041e703841c30e0390382781070841e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
