import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p511 : run (boxS T true false) 60 4939776 3342336 73728 65536 16384 20480 0x30e0c390c3830e70c3830e430e0c39e0c38107041e430e04c1079c107041e041c10790c13810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p512 : run (boxS T true false) 60 4792320 3276800 73728 131072 20480 24576 0x30e0c390c83270c83241e0c3830e4320c9c320c907904c138130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
