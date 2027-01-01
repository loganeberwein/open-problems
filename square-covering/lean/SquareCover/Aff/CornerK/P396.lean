import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1082 : run (boxS T true false) 60 6488064 3670016 589824 524288 49152 57344 0x30e0c39c0c3830e7b00c3830e700701e041c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1083 : run (boxS T true false) 60 8257536 3670016 1179648 524288 49152 57344 0x30e04c139c0c0781304e7b001c3809070e7030e09ee00c3827030e09ec030e039c0c3830e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1084 : run (boxS T true false) 60 5898240 3670016 1179648 524288 57344 65536 0xc39c030e7b00301e7001c079ee000701e7001c079ec0009c030e79c0030e700c079e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
