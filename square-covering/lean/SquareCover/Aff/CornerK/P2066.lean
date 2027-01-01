import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5449 : run (boxR T) 60 1966080 393216 131072 131072 434176 442368 0x30e0c9041c078070e70c3830e40701e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5450 : run (boxR T) 60 1703936 655360 131072 131072 434176 442368 0x304e0c10790c3830e7041c09078107082409e43041e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5451 : run (boxR T) 60 1638400 917504 65536 131072 434176 442368 0x20900e7024209e0832430e0c39c0c8072790241c203908278203908270c383041e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
