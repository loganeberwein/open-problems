import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4065 : run (boxR T) 60 655360 1966080 131072 131072 303104 311296 0x107041e041c10790c3830e7041c1078107041e41070824209e041c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4066 : run (boxR T) 60 917504 1835008 131072 262144 303104 311296 0x1070824e041c2107904c3810704e704c107809304e430e0c39e0c3830e430e01c9c30e090c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4067 : run (boxR T) 60 1179648 1310720 131072 262144 303104 311296 0x30e04c139083270c830e409e0824209c10827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
