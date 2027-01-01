import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1965 : run (boxR T) 60 393216 655360 131072 131072 73728 81920 0x824209e0c209082790384209c320c9080e78103830e70c824130e04c39e704c1381304e41030e70420c9e030e0c9c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1966 : run (boxR T) 60 393216 917504 131072 131072 73728 81920 0x1e10c10780704209e7041c81072410701e0409c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
