import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1163 : run (boxS T true true) 60 4128768 1179648 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee041c107830e0c390c3830e70c3830e430e0c39ec107041e0c3830e41c0c3907bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1164 : run (boxS T true true) 60 2949120 3538944 589824 1179648 24576 32768 0x107041e041c107b041c10780907041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
