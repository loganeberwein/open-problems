import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p238 : run (boxS T true false) 60 4571136 3538944 147456 131072 40960 49152 0x701e7001c079e00701e041c1079c01c078107041e79c001c39c030e780c381304e70320c9e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p239 : run (boxS T true false) 60 4423680 3932160 294912 262144 40960 49152 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p240 : run (boxS T true false) 60 1179648 3670016 1179648 524288 49152 57344 0x1c07b00380e7030e0c39ee008700e039ec030e0c39c0c387ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p241 : run (boxS T true false) 60 2949120 3670016 589824 524288 49152 57344 0x3209c07b00701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p242 : run (boxS T true false) 60 3833856 3670016 294912 524288 49152 57344 0x701e0241c1079c0c38130e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
