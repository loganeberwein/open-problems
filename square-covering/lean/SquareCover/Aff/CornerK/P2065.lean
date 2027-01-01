import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5447 : run (boxR T) 60 1900544 131072 65536 131072 434176 442368 0x210c82704209e04209c1082790830e4209c20c390827830e0c390c380701e70c3830e430e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5448 : run (boxR T) 60 2031616 131072 65536 131072 434176 442368 0x2090c3832708430e09e04209c1082790c3830e4209c320c390827830e0c904c380701e70c3830e430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
