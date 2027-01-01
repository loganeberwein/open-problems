import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p932 : run (boxS T true true) 60 3833856 9142272 294912 294912 49152 57344 0x1070041e4041e01079c209082780e03903827084e4041e0139010780e7084e038072430e041c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p933 : run (boxS T true true) 60 4423680 8847360 294912 589824 49152 57344 0x107041e0c381304e41c30e04c13907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p934 : run (boxS T true true) 60 1179648 5898240 1179648 1179648 57344 65536 0x30e0c38301ec30e01c07bb02c0b830e01c07b0c380701eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
