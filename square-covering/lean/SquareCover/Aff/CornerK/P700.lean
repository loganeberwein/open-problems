import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1870 : run (boxR T) 60 851968 655360 65536 131072 65536 73728 0x107041e01c830e401c9c10790c3830e41c30e0c9004e7830e0409c904c13801c90270e7084130e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1871 : run (boxR T) 60 983040 589824 65536 65536 65536 69632 0x701e03901078304e7040e09c210c832780421e410702409e0c304e039079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
