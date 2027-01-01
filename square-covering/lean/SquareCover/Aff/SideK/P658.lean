import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1893 : run (boxS T true true) 60 7372800 8847360 294912 589824 49152 57344 0x10700801e4201079e402409e00e010790107807041e79e0241c00e409e01c3041e041c2139082790138130241e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1894 : run (boxS T true true) 60 7962624 8847360 294912 589824 49152 57344 0x107041e0c830e4c20c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1895 : run (boxS T true true) 60 8847360 8257536 589824 1179648 49152 57344 0x107041e041c107b041c1078024c139070381304e4ee041c10781082704209ec1070e024201c9c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
