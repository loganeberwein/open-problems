import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1513 : run (boxS T true true) 60 5308416 1179648 589824 1179648 57344 65536 0x1c07b0072e04c1380c3830e7030e0c39ec1304e030e0c39c0c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1514 : run (boxS T true true) 60 6488064 1179648 589824 1179648 57344 65536 0xc3b0301ee01380900e7082430e0c39ec1304e030e0c39c0c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1515 : run (boxS T true true) 60 5898240 3538944 1179648 1179648 57344 65536 0x1304e3041c1078e0b041c10782c107041e0c3b82e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
