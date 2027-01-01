import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5405 : run (boxR T) 60 1703936 1310720 131072 262144 425984 434176 0x130e082410c3830e701e0321c079c10c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5406 : run (boxR T) 60 1966080 1179648 131072 131072 425984 434176 0x1302409e0241c21082790c3830824e704209c0780870e420907080e42039e080e4209c32103830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5407 : run (boxR T) 60 1966080 1441792 131072 131072 425984 434176 0x209041c07810727082409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5408 : run (boxR T) 60 1835008 1835008 262144 262144 425984 434176 0x201c107b01c078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
