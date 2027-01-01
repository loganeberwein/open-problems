import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3282 : run (boxR T) 60 589824 655360 65536 131072 245760 253952 0x21072041c13903813270c8243209e041c13830e41320c39c0c90790382430e09c30e0901c02780e780c9070421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3283 : run (boxR T) 60 720896 589824 65536 65536 245760 253952 0x21308421e04c079038430e039c2090c832780870421e7041c810704e4204c9e04c81324041e039c1070e0c390c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
