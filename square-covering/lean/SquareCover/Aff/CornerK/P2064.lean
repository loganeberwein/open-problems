import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5445 : run (boxR T) 60 1769472 131072 65536 131072 434176 442368 0x1082704209e04209c09082790830e409c20c39027830e0c390c138107041e70c3830e41304e0409c10279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5446 : run (boxR T) 60 1703936 393216 131072 131072 434176 442368 0xe0c390c380701e70c3830e4301e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
