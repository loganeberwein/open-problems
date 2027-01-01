import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1780 : run (boxS T true true) 60 5308416 8257536 589824 1179648 16384 24576 0x107041e040c39c1030e7b041c10781030e7040c39ee030e41c09078107041ec0907030e41e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1781 : run (boxS T true true) 60 6488064 8257536 589824 1179648 16384 24576 0x107041e0420c39c1030e7b041c10781030e7040c39ee030e41c0c39078107041ec0c3907030e41e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
