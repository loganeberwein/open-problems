import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5036 : run (boxR T) 60 1179648 1179648 131072 131072 385024 393216 0x107041e041c107901c078107041e70241c20907830e0c3907083240e0c39e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5037 : run (boxR T) 60 1179648 1441792 131072 131072 385024 393216 0x10701e041c3904c1078209027024209e70c38130241e410701e0209c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
