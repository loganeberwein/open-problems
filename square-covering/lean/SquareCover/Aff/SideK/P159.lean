import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p471 : run (boxS T true false) 60 4866048 3014656 147456 131072 53248 57344 0x21070c380e40e1e041c21079041c107810704e70c3830e421c320907830e0907041e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p472 : run (boxS T true false) 60 5160960 2752512 147456 131072 49152 57344 0x304e0c390c3830e7041c1381304e4320c9e0c3830e430e0c39c30e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p473 : run (boxS T true false) 60 5160960 3014656 147456 131072 49152 53248 0x13041e0c1390c3830e7041c1078107041e4107041e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
