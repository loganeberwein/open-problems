import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5296 : run (boxR T) 60 1638400 917504 65536 131072 417792 425984 0x10701e041c079041c078072413041e041c1079c21041c0780727821041c07810701e70407209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5297 : run (boxR T) 60 1769472 851968 65536 65536 417792 425984 0x203908270c1383041e42039e038304e4209c10701e041c079013813041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5298 : run (boxR T) 60 1769472 983040 65536 65536 417792 425984 0x30e0c90c3830e7041301e01c9e04301e04c079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
