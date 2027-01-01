import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5106 : run (boxR T) 60 589824 1966080 65536 131072 393216 401408 0x30e0c90c3832708421e084320c39c390209c0781070e4213041e039c0c90c38327830e0c39070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5107 : run (boxR T) 60 720896 1900544 65536 65536 393216 401408 0x4e0c3903830e70241c209082780e107082421e430e041c39e041c10781070e4304e04c39c304e090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
