import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p659 : run (boxS T true false) 60 9142272 3670016 294912 524288 32768 40960 0xc07830e0c39070c3830e41e430e041c1079c0701e0c3830e41c30e0c3907904c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p660 : run (boxS T true false) 60 4866048 3276800 147456 131072 40960 45056 0x107041e041c1079041c1078107041e70380e41c30e0c390c380e780e09070c3830e40e039e410708241e041c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
