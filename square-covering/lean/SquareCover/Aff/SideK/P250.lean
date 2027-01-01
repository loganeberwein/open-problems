import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p722 : run (boxS T true true) 60 4276224 4571136 147456 147456 16384 24576 0x107009082780824209e40824209e020908279e040c39c0824209e02090827902090827830832420c9e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p723 : run (boxS T true true) 60 4571136 4423680 147456 294912 16384 24576 0x107041e040c39c1030e79041c10780c3901304e7030e404c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p724 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 24576 32768 0xcb03830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p725 : run (boxS T true true) 60 589824 2949120 589824 589824 24576 32768 0x302090782e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
