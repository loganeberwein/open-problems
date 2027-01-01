import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p467 : run (boxS T true false) 60 9142272 2621440 294912 524288 40960 49152 0x30e0c390c3830e70c3830e430e0c39e03830e420c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p468 : run (boxS T true false) 60 5013504 2359296 294912 262144 49152 57344 0x32090704e041c1390c383270c3830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p469 : run (boxS T true false) 60 4866048 2752512 147456 131072 49152 57344 0x30e0c39070841e0c83241c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p470 : run (boxS T true false) 60 4866048 3014656 147456 131072 49152 53248 0x107041e041c1079041c138130e7041c13810704e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
