import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p393 : run (boxS T true false) 60 5750784 2359296 147456 262144 16384 24576 0xe0c3903830e70c3830e4320c9e0c38107041e430e041c1079c13041e041c10790c81327903241c1383204c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p394 : run (boxS T true false) 60 5455872 2752512 147456 131072 16384 24576 0x30e041c10790c383041e70c1078107041e43204c9e041c1078107041e4107041e041c1079c107041e041c107904c813279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
