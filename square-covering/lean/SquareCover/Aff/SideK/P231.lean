import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p661 : run (boxS T true false) 60 4792320 3276800 73728 131072 45056 49152 0xc3903827030e430e0c39e0380e4209c30e0c390c3830e79041c0e039078107038241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p662 : run (boxS T true false) 60 4939776 3276800 73728 131072 45056 49152 0x1070241e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p663 : run (boxS T true false) 60 4866048 3538944 147456 131072 40960 49152 0x7009e01c08279c00c39c030e780c3830e7030e0c139e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
