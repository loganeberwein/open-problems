import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p484 : run (boxS T true false) 60 8847360 2621440 589824 524288 49152 57344 0xe0c3900e70c3830e430e0c39e041c0e0c3900e7b0c8324320c9c2039078320c90c8327041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p485 : run (boxS T true false) 60 5013504 2359296 294912 262144 57344 65536 0x30e0c39070c8241e0c383241c107904c3830e704c38130e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p486 : run (boxS T true false) 60 4866048 2752512 147456 131072 57344 65536 0x210704e04c1390c83270c3830e41e04c38130e421c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
