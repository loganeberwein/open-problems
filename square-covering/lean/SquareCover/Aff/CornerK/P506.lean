import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1350 : run (boxS T true true) 60 2949120 8257536 589824 1179648 49152 57344 0x10700e401079e04c0139027b0c8324070e01c9c10781304e04c90704ee0c1078041ec1070e041cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1351 : run (boxS T true true) 60 4128768 7667712 589824 589824 49152 57344 0x30e3082421c10781072e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1352 : run (boxS T true true) 60 3833856 8552448 294912 294912 49152 57344 0x20c3907013804e4209c8130e04c9082724320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
