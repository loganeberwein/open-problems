import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5137 : run (boxR T) 60 655360 393216 131072 131072 401408 409600 0x13084e0c0790c078070409e7041c21078107041e410704209e024209c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5138 : run (boxR T) 60 917504 262144 131072 262144 401408 409600 0x130e0c390c3830e70c3830e430e0c079e0c3830e41070209e082409c08279c30e0c1390321c10780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
