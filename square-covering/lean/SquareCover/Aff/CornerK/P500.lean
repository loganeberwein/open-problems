import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1335 : run (boxS T true true) 60 2949120 8847360 589824 589824 32768 40960 0x41e0107901078041e7041c8410721e0c107810270409e4209c1070e1087b041c107830e130c384ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1336 : run (boxS T true true) 60 4128768 7667712 589824 589824 32768 40960 0x1304e3080e4209c3820908272e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
