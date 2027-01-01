import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p186 : run (boxS T true false) 60 3833856 3670016 294912 524288 24576 32768 0x1c39c032780c38130e7021e700701e01c39e0c8241c13810704e4320c9c1320c907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p187 : run (boxS T true false) 60 4276224 3276800 147456 131072 24576 32768 0x10704e041c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p188 : run (boxS T true false) 60 4276224 3538944 147456 131072 24576 28672 0x130e0c907041e0c83241c107904c3832704c38130e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p189 : run (boxS T true false) 60 4276224 3538944 147456 131072 28672 32768 0x70e041c1390c8270c83241e04c38130e41c2107904c38130e7041c1381304e421e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
