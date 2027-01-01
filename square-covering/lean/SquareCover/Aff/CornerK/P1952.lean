import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5158 : run (boxR T) 60 1769472 720896 65536 65536 401408 409600 0x4e04c10790827041c2107809070209e4304e04c1079e04c090781070841e430e0c139c0272021c904c090781070841e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5159 : run (boxR T) 60 1703936 917504 131072 131072 401408 409600 0x10701e01c07908410701e041c079c108278101c8270421e701c3830e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
