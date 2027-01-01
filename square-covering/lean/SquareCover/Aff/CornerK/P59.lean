import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p163 : run (boxS T true false) 60 3538944 1572864 1179648 524288 32768 40960 0x20c3b030ee0038780209c3808270e70c3830e4320c9ec20390c3830e708240c9e0c832430e0c39c20c90c8327ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p164 : run (boxS T true false) 60 1179648 1572864 1179648 524288 40960 49152 0x8270824209e0824c3b0824c3830ee0c3830ec30e0c07ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
