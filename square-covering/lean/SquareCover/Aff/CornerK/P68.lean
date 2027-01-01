import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p184 : run (boxS T true false) 60 1769472 2621440 589824 524288 8192 16384 0x1070241e0430e039c30e0c390c3830e7b030e430e0c1079c301e01c10790c381304e7830e04c390c83270c84ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p185 : run (boxS T true false) 60 3538944 2621440 1179648 524288 8192 16384 0xc907041e041c107b041c1078107041ee041c1078107041ec107041e041c107ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p186 : run (boxS T true false) 60 589824 2621440 589824 524288 16384 24576 0x30e0c390c83270c84e0c3b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
