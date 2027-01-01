import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5174 : run (boxR T) 60 589824 1638400 65536 65536 401408 409600 0x1070c3804e409e0824209c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5175 : run (boxR T) 60 589824 1769472 65536 65536 401408 409600 0x30e0c1390c380e708070e430e041c1079e04c10783084e40e0c39c1070e04c3904c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5176 : run (boxR T) 60 720896 1703936 65536 131072 401408 409600 0x30380e41e0241c2039082790c13810702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
