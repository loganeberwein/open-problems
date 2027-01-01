import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1358 : run (boxS T true true) 60 2949120 8257536 589824 1179648 57344 65536 0x107041e04c13b02401e039c2090c83278209070841ee0801ec1070e041cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1359 : run (boxS T true true) 60 4128768 7667712 589824 589824 57344 65536 0x30e3009c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1360 : run (boxS T true true) 60 3833856 8552448 294912 294912 57344 65536 0x13004e4209c2093804e01390827084e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1361 : run (boxS T true true) 60 3833856 9142272 294912 294912 57344 65536 0x10702041c9041c81072780c8243209e4041c8107241072041c9e001e401e01079c32090c8279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
