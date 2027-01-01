import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4022 : run (boxR T) 60 1966080 655360 131072 131072 303104 311296 0x1070841e041c1079041c1078107041e70841c209078090708241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4023 : run (boxR T) 60 1966080 917504 131072 131072 303104 311296 0x21082704209e021c0790241c0e0908782090270824209e70421c2108780701e430e0908327082430e09e084209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
