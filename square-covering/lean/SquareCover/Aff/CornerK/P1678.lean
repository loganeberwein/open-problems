import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4442 : run (boxR T) 60 720896 589824 65536 65536 339968 344064 0x30e0c0790c13830e701c380701e41070824209e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4443 : run (boxR T) 60 720896 720896 65536 65536 335872 344064 0x20903830e70380e430e0c39e082430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4444 : run (boxR T) 60 589824 917504 65536 131072 335872 344064 0x10704209e041c10827908240e039c20390c3830e782090c3830e703830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
