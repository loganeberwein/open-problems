import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3421 : run (boxR T) 60 1310720 1310720 262144 262144 253952 262144 0x107041e084209c1087b08241c0e09087810827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3422 : run (boxR T) 60 1179648 1835008 131072 262144 253952 262144 0x2090870c38240e09e041c1078301e404e04c139c07021e0c9084c20902781070841e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3423 : run (boxR T) 60 1441792 1835008 131072 262144 253952 262144 0x10c3830e708430e0c9e030e41c30e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
