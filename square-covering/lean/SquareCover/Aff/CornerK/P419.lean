import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1139 : run (boxS T true true) 60 1769472 3538944 589824 1179648 8192 16384 0x1030e7040c39e041c30e107b040c39c1030e7830e1070c3830e41ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1140 : run (boxS T true true) 60 2949120 1179648 589824 1179648 8192 16384 0x107041e041c107b041c1078107041ee041c107810c38130e70430e0c39ec107041e0430e0c39c10c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
