import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p86 : run (boxS T true false) 60 1179648 1572864 1179648 524288 16384 24576 0x90703241e04cb04c8e0c3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p87 : run (boxS T true false) 60 3538944 1572864 1179648 524288 16384 24576 0x107041e041c107b041c1078107041ee041c107810380e70380e430e0c39ec10827041e08241c107ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p88 : run (boxS T true false) 60 2359296 1572864 2359296 524288 24576 32768 0x30e0c3b0c3830ee0c380209c380e70c3830e4320c39ec082701e08241c3ba04c13832c323830ea (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
