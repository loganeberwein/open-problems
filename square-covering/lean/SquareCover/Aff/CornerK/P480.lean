import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1281 : run (boxS T true true) 60 589824 8847360 589824 589824 8192 16384 0x107041e0430e0c39c10c3830e7b041c041e0c1079010783041e7810c3830e7010783041e43041e0c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1282 : run (boxS T true true) 60 1769472 8257536 589824 1179648 8192 16384 0x107041e0430e0c39c10c3830e7b041c107810c3830e70430e0c39ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
