import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5478 : run (boxR T) 60 589824 1376256 65536 65536 434176 442368 0x107041e041c079013804e701c832410701e041c079e041c078070e413041e041c1079c209041c3807279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5479 : run (boxR T) 60 589824 1507328 65536 65536 434176 442368 0x20901c383270824209e08243209c108279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5480 : run (boxR T) 60 720896 1376256 65536 65536 434176 442368 0x907013804e409e0804e41c13041e041c10790804e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
