import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2753 : run (boxR T) 60 655360 786432 131072 262144 155648 163840 0x10380e70841c20938107084e41072041c9e0209c380e430e0c139c204c90c38130e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2754 : run (boxR T) 60 917504 786432 131072 262144 155648 163840 0x210827084209e04c3830e409c30e0c9082783210830e7030e0c39e421c08270209e030e0c39c0c387903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
