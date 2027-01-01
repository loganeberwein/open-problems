import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4386 : run (boxR T) 60 458752 2031616 65536 65536 327680 331776 0x108702421e04c1390c210827830209e70240e09c20390c38278107084209e4209027024e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4387 : run (boxR T) 60 458752 2031616 65536 65536 331776 335872 0x3009e01c079042039c2090832782108270c824209e70409c13810827024209e4090701e08241c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
