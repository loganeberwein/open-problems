import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5433 : run (boxR T) 60 1114112 131072 65536 131072 434176 442368 0x10827024209e024209c21082790830e409c20c9027830e0c3904c381027009e70c3830e430e009c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5434 : run (boxR T) 60 1245184 131072 65536 131072 434176 442368 0x1082704209e024209c09082790830e409c20c39027830e0c3904c13810270409e70c3830e41304e0409c10279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
