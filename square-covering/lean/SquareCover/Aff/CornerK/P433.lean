import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1169 : run (boxS T true true) 60 2949120 1179648 589824 1179648 32768 40960 0x107041e041c107b041c078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1170 : run (boxS T true true) 60 4128768 1179648 589824 1179648 32768 40960 0x107041e041c107b041c1078107041ee04209c10780c390c3830e703830e430e0c39ec107041e0c3830e41c320907bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
