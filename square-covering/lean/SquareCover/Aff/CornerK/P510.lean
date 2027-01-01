import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1362 : run (boxS T true true) 60 4423680 8847360 294912 589824 57344 65536 0x107041e04c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1363 : run (boxS T true true) 60 5013504 294912 294912 294912 0 8192 0x41c1079040c39c030e7810c3830e70430e0c079e70107041e4030e7020c39e0430e01c079c10c380701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1364 : run (boxS T true true) 60 5013504 884736 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
