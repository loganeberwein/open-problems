import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p103 : run (boxS T true false) 60 3538944 2621440 1179648 524288 24576 32768 0x10704e04c390870c8241e04c3b04c3830ee04c107830ec107041e04c107ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p104 : run (boxS T true false) 60 2359296 2621440 2359296 524288 32768 40960 0x10704e041c1390c8270c83241e04c3b041c13832e0c380ec30e0c3ba0c3830ec304e0c3b810704e0cb0c8ea (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
