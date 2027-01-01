import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p166 : run (boxS T true false) 60 4644864 3735552 73728 65536 18432 20480 0x107041e041c1079041c1078107041e7041c203902780390270c3830e40e0c39e4107041e041c0e0c3900e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p167 : run (boxS T true false) 60 4608000 3833856 36864 32768 16384 18432 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p168 : run (boxS T true false) 60 4608000 3899392 36864 32768 16384 18432 0xc3830e7030e0c39e030e430e0c39c0c0790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
