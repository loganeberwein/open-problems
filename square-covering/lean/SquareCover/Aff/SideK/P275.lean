import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p800 : run (boxS T true true) 60 884736 7667712 294912 589824 16384 24576 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p801 : run (boxS T true true) 60 589824 8847360 589824 589824 16384 24576 0x9030e7040c39e0107041e4041c1079c041c10790107041e7b040c9c1027801c07901304e700701e404c139ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
