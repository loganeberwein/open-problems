import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p611 : run (boxS T true false) 60 4939776 3538944 73728 131072 24576 28672 0x30e0c390380e70c3830e430e0c39e0c3830e40e0c39c30e0c1390c3830e79041c0e03908278209070c3830e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p612 : run (boxS T true false) 60 4792320 3473408 73728 65536 28672 32768 0x30e0c390380e70c138304e430e0c39e0c3830e40e0c39c304e0c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
