import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2230 : run (boxR T) 60 1703936 1310720 131072 262144 90112 98304 0x4c139070813084e421e084087021e01c079c30e0908421c1027807021e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2231 : run (boxR T) 60 1966080 1310720 131072 262144 90112 98304 0x4c1390701304e41e0c840701e0c39c2101c07830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2232 : run (boxR T) 60 1835008 1835008 262144 262144 90112 98304 0xe0430e1c10c0787b041c0e103878101c07827038408701e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
