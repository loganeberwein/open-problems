import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4118 : run (boxR T) 60 720896 917504 65536 131072 311296 319488 0x7041e01c10790430e0c39c2090c3830e78090c3830e7082430e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4119 : run (boxR T) 60 851968 655360 65536 131072 311296 319488 0x10708240e039e041c2090380e7908240e039c30e0c390c3830e782090380e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4120 : run (boxR T) 60 983040 655360 65536 131072 311296 319488 0x301e0c07901c107807041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
