import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3615 : run (boxR T) 60 1441792 1835008 131072 262144 270336 278528 0x3041e0c079013830e7041c108780701e4107084209e041c1079e0841c30e0390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3616 : run (boxR T) 60 1703936 1310720 131072 262144 270336 278528 0x32090c3830e7082430e0c9e041c07830e42108270421e041c1079c070e0c390421c10780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
