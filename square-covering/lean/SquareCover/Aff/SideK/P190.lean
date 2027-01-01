import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p553 : run (boxS T true false) 60 5234688 3735552 73728 65536 16384 20480 0x30e0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p554 : run (boxS T true false) 60 5234688 3866624 73728 65536 16384 20480 0xc3830e7030e0c139e0c38107041e430e0c139c0701e041c107904c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
