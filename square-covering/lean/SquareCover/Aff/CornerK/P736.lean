import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1963 : run (boxR T) 60 393216 262144 131072 262144 73728 81920 0x907041e0209c2090279041c8107041e700e41e04209c0781082701e41072041c9c0701e01c079027b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1964 : run (boxR T) 60 131072 786432 131072 262144 73728 81920 0x101c078708240701e09e04c138107041e408701e01c079c130824209e0241c0e1080e7901c209082780708240e039e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
