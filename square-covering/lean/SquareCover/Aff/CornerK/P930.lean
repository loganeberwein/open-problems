import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2491 : run (boxR T) 60 917504 1966080 131072 131072 122880 131072 0x30e02430e1c10c3879030e4c0c3938270c209027810c0782704070039e0139e40c390870130e41e04c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2492 : run (boxR T) 60 1179648 1310720 131072 262144 122880 131072 0x20907041e04210c3830e7030e0c39e030e0c9c0c879c1030e09c108780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
