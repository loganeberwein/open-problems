import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5443 : run (boxR T) 60 1441792 917504 131072 131072 434176 442368 0x82720c908242039c20908327830e01c90c07813041e7030e01c9e70408720c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5444 : run (boxR T) 60 1638400 131072 65536 131072 434176 442368 0x1082704209e024209c09082790830e409c20c39027830e0c3904c13810270409e70c3830e41304e0409c10279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
