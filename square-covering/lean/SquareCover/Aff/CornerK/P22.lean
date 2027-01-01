import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p66 : run (boxS T false false) 60 1572864 1572864 524288 524288 57344 65536 0x30e08430e09c210c3827b08421c30e0c390c3830e782101c07830e70c3830e40701e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p67 : run (boxS T true false) 60 147456 262144 147456 262144 0 8192 0x701e041c107902430e0c39c30e0c390c0e13830e7830e0c390c38030e700c39e70c3830e4300e039e00c39c03830e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
