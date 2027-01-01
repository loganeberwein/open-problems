import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p530 : run (boxS T true false) 60 5087232 3473408 73728 65536 16384 20480 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e041c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p531 : run (boxS T true false) 60 5087232 3604480 73728 65536 16384 20480 0x30e0c390c3830e70c3830e430e0c39e0c3813041e430e0c139c3041e041c10790c138107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
