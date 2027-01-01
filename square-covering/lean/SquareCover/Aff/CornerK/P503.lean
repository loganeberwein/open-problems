import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1342 : run (boxS T true true) 60 2949120 8257536 589824 1179648 40960 49152 0x107038070e4041e041c1079e04c13084e04c1390827b0c841c10781304ee041c10781027041ec30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1343 : run (boxS T true true) 60 4128768 7667712 589824 589824 40960 49152 0x30e3082409c38090272e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1344 : run (boxS T true true) 60 3833856 8552448 294912 294912 40960 49152 0x3009e0c009e0107908279013804e704c824209c8209072421e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
