import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4998 : run (boxR T) 60 1638400 655360 65536 131072 385024 393216 0x2107041e041c10790824090701e01c079c108782101c827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4999 : run (boxR T) 60 1769472 589824 65536 65536 385024 389120 0x90701e0841c08279013813041e7021c8241070841e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5000 : run (boxR T) 60 1769472 589824 65536 65536 389120 393216 0x13041e041c209079080e70841c082780272413041e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5001 : run (boxR T) 60 1769472 720896 65536 65536 385024 393216 0x209009c0878082727084209e084209c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
