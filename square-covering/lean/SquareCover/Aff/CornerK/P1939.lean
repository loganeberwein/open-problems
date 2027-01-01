import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5126 : run (boxR T) 60 65536 655360 65536 131072 401408 409600 0x13210701e04209c1082790c3830e430e01c079c20c3901c0278108704209e7830e0c3904c138270c07830e413041e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5127 : run (boxR T) 60 196608 589824 65536 65536 401408 409600 0x13204c90830e70c3830e40e0c079e0138304e40e09c30e0c390c138279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
