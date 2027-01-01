import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5483 : run (boxR T) 60 655360 1703936 131072 131072 434176 442368 0x1087041e041c0790824070e0c9c20908278209082704209e701c3830e410827041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5484 : run (boxR T) 60 655360 1966080 131072 131072 434176 442368 0x32090c3830e70382430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5485 : run (boxR T) 60 851968 1638400 65536 65536 434176 442368 0x10701e01c079013804e701c824107041e041c079e01c3832413041e041c079c20901c07807279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
