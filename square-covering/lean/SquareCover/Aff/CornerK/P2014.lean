import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5319 : run (boxR T) 60 1835008 1835008 262144 262144 417792 425984 0x1e041c107b0c138108270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5320 : run (boxR T) 60 65536 65536 65536 65536 425984 434176 0x30e0c107901c0878304e70c21087810701e41087082421e0841c1079e04c107830e430e09c1070e090c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5321 : run (boxR T) 60 65536 196608 65536 65536 425984 434176 0x20903830e70c107830e43041e0c39e0c3830e40701e01c39c320c90c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
