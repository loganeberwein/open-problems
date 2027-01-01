import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p748 : run (boxS T true true) 60 4276224 4571136 147456 147456 24576 32768 0x107038041e4041e01079e041c041e01079010780409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p749 : run (boxS T true true) 60 4571136 4423680 147456 294912 24576 32768 0x107041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p750 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 32768 40960 0xcb0382e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p751 : run (boxS T true true) 60 589824 2949120 589824 589824 32768 40960 0x302090782e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p752 : run (boxS T true true) 60 294912 4128768 294912 589824 32768 40960 0x9030e70240209e0c03801e79e0c38107041e41c3080e42039e041c0e0107903804e79020907808241e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
