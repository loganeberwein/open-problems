import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1495 : run (boxS T true true) 60 5898240 3538944 1179648 1179648 49152 57344 0x107041e3041c10782e3041c107830ec107041e0c13b82e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1496 : run (boxS T true true) 60 7667712 1179648 589824 1179648 49152 57344 0x20c07b00701ee04c13803930830e4ec1304e0830e4c20c3903830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1497 : run (boxS T true true) 60 8847360 1179648 589824 1179648 49152 57344 0xe041c07b041c8103270ee01c10780e0c39070c3830e41ec10704e0c83241c093bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
