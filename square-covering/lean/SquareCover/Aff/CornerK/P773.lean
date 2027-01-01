import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2063 : run (boxR T) 60 262144 262144 262144 262144 81920 90112 0x1072041c90c81327041e04c1381027041e41c130e01c07907b041c304e020907908327830e0c390870c3830e40e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2064 : run (boxR T) 60 131072 786432 131072 262144 81920 90112 0x1041c1078107041e70824107041e01c079e04130e0409c079c0824209e010827901c209082781070824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
