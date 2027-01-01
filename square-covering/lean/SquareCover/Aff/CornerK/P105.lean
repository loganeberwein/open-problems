import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p285 : run (boxS T true false) 60 3833856 3670016 294912 524288 24576 32768 0xc39c030e780c3830e7030e0c39e70030e700c39e030e0c39c0c3879e04c138130e4321c130e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p286 : run (boxS T true false) 60 4423680 3407872 294912 262144 24576 32768 0xe0390c3830e7041c209380704e41e03830e430e0c39c0704e0c907904c3830e7041c1381304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
