import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5437 : run (boxR T) 60 1376256 131072 65536 131072 434176 442368 0x1082704209e0824209c209082790830e409c20c39027830e0c3904c13810270409e70c3830e41304e0409c10279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5438 : run (boxR T) 60 1507328 131072 65536 131072 434176 442368 0x1082704209e024209c209082790830e409c20c39027830e0c3904c13810270409e70c3830e41304e0409c10279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
