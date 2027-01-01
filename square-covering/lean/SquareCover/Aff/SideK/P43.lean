import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p133 : run (boxS T true false) 60 4202496 3801088 73728 131072 16384 20480 0x4c38130e701e01c078090704e41320c9c320c9079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p134 : run (boxS T true false) 60 4349952 3735552 73728 65536 16384 20480 0x130e04c907041e0c83241c107904c8132704c3813241e0c8241c13810704e4320c9c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
