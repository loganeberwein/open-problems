import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p179 : run (boxS T true false) 60 4644864 3735552 73728 65536 22528 24576 0x107041e041c1079041c1078107041e7041c03907810708241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p180 : run (boxS T true false) 60 4644864 3866624 73728 65536 20480 24576 0x701e01c079c009c030e780827030e0c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p181 : run (boxS T true false) 60 4571136 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p182 : run (boxS T true false) 60 294912 3670016 294912 524288 24576 32768 0x1c00e78300e039e70030e701e030e0c39c39e0c209381304e420c9c209320c93b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
