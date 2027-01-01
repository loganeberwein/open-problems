import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p144 : run (boxS T true false) 60 4349952 3735552 73728 65536 22528 24576 0x1c07904c381327030e41e01c3810704e4320c9c320c9079041c1381304e7041c13810704e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p145 : run (boxS T true false) 60 4349952 3866624 73728 65536 20480 24576 0x701e7001c39e00701e041c1079c01c38130e79c00c9c07808701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p146 : run (boxS T true false) 60 4276224 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
