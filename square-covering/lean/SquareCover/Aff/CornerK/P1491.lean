import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3964 : run (boxR T) 60 131072 786432 131072 262144 303104 311296 0x30e0c390c3830e70c8324320c9e0c3830e4070e041c079c320c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3965 : run (boxR T) 60 327680 655360 65536 131072 303104 311296 0x107041e04209c10790824209c0907820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3966 : run (boxR T) 60 458752 655360 65536 131072 303104 311296 0x30e0c390c3830e70824320c39e0c3830e430e039c20c90c832790c3824209c320c9087820908270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
