import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p904 : run (boxS T true true) 60 2949120 8847360 589824 589824 32768 40960 0x41e0107901078024209e7041c8410721e0c2090278090270824209e40e041c1079c107210c87b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p905 : run (boxS T true true) 60 4128768 7667712 589824 589824 32768 40960 0x107041e041c107b01078041e4041e01c1079c107807041e041c1079041c107810727041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p906 : run (boxS T true true) 60 3686400 8552448 147456 294912 32768 40960 0x130e0c907 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
