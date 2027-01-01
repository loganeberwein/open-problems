import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p671 : run (boxS T true false) 60 6193152 3670016 294912 524288 40960 49152 0x701e4107041e041c1079c021c0c382790841c30e03908781070841e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p672 : run (boxS T true false) 60 6782976 3670016 294912 524288 40960 49152 0x701e4107041e041c1079c01c079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p673 : run (boxS T true false) 60 7667712 3670016 589824 524288 40960 49152 0x30e430e0c39c0c390c3830e7b00c0790c3830e700701e413041e04c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
