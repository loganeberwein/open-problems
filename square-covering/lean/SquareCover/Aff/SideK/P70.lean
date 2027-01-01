import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p203 : run (boxS T true false) 60 4276224 3801088 147456 131072 24576 28672 0x701e0c83241c1079c0c38130e78030e04c39c08790841c13810704e70070e41320c9e7008701e03241c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p204 : run (boxS T true false) 60 4276224 3801088 147456 131072 28672 32768 0x701e700c39e7000c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p205 : run (boxS T true false) 60 4276224 4063232 147456 131072 24576 32768 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p206 : run (boxS T true false) 60 4460544 3735552 36864 65536 24576 26624 0x301e0c139c01c078107041e790c3830e430e0c39c1304e04c3907830e0c390c832704c38130e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
