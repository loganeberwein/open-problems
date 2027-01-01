import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5313 : run (boxR T) 60 917504 1835008 131072 262144 417792 425984 0x320c390c3830e70832430e0c39e0c3830e41070421e0c39c070e0c39041c10780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5314 : run (boxR T) 60 1310720 1310720 262144 262144 417792 425984 0x107041e04209c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5315 : run (boxR T) 60 1179648 1835008 131072 262144 417792 425984 0x1304e0241c210790c383270c3830e430e039e0c3830e4039c301e0c390c107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
