import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p607 : run (boxS T true false) 60 4866048 3276800 147456 131072 28672 32768 0x107041e041c1079041c1078107041e708241c30e0c390878209070c3830e41e410704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p608 : run (boxS T true false) 60 4792320 3473408 73728 65536 24576 28672 0x30e0c390c3830e70c1383041e430e0c39e0c3830e430e0c39c3041e04c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
