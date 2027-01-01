import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2079 : run (boxR T) 60 327680 1179648 65536 131072 73728 81920 0x90704e009380409e42039c041c9079041c382090270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2080 : run (boxR T) 60 458752 1179648 65536 131072 73728 81920 0x130e0c821072420c9c82108270e010790241c380870841e724093208130e409c9c10790c3804c930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2081 : run (boxR T) 60 327680 1441792 65536 131072 73728 81920 0x824209e020908279008780e420c1079c320c9030e7808240720c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
