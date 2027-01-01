import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p140 : run (boxS T true false) 60 4386816 3833856 36864 32768 19456 20480 0x701e01c079041c1078107041e701c0780701e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p141 : run (boxS T true false) 60 4386816 3899392 36864 32768 18432 20480 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p142 : run (boxS T true false) 60 4202496 3801088 73728 131072 20480 24576 0x70e0c39c0c82790c83241c1078210704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p143 : run (boxS T true false) 60 4349952 3735552 73728 65536 20480 22528 0x10704e041c1390870c8241e04c38130e41c107904c38130e704c138130e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
