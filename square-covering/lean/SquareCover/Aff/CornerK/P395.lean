import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1080 : run (boxS T true false) 60 8257536 3670016 1179648 524288 40960 49152 0x701e430e0c39c01c0790c3830e7b001c39084c3830e7030e4320c9ee00c39027030e41ec030e40e039c0c390c3830e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1081 : run (boxS T true false) 60 5308416 3670016 589824 524288 49152 57344 0x701e041c1079c01c078107041e7b001c038278107041e700c3830e70301e0c1079e0240e039c0c390c10783041e79ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
