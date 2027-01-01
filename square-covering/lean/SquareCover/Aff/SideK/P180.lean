import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p525 : run (boxS T true false) 60 4939776 3604480 73728 65536 20480 24576 0x30e0c390c3830e70c1383041e430e0c39e0c38304e430e0c39c13041e041c10790c38304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p526 : run (boxS T true false) 60 5087232 3211264 73728 65536 16384 20480 0xc3900e70c3830e40e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p527 : run (boxS T true false) 60 5087232 3342336 73728 65536 16384 20480 0xe0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
