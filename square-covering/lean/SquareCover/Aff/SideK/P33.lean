import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p105 : run (boxS T true false) 60 2359296 2621440 2359296 524288 40960 49152 0x320c907041e08241c10790c3832704c38130e41e04c13b0c8241c13832e04c38c203ba0c3830ec30e0c3b8304e0cb0c8ea (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p106 : run (boxS T true false) 60 1179648 2621440 1179648 524288 49152 57344 0xe0c3b04c09382e04c1382c30e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p107 : run (boxS T true false) 60 2949120 2621440 589824 524288 49152 57344 0x130e30801ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
