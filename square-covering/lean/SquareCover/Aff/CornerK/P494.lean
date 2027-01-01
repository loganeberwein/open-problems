import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1317 : run (boxS T true true) 60 1769472 5898240 589824 1179648 24576 32768 0x30e0c3b0c3830ee01c078107041ec070e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1318 : run (boxS T true true) 60 589824 7667712 589824 589824 24576 32768 0x13041e0c107b041c0e01079038041e78107038041e40e01079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1319 : run (boxS T true true) 60 589824 8847360 589824 589824 24576 32768 0x107041e041c107b041c039080e7810708041e40e01079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1320 : run (boxS T true true) 60 1769472 8257536 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee04c1382c1304e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
