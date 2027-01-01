import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p14 : run (boxS T false false) 60 524288 1572864 524288 524288 24576 32768 0x13010780e40e039e0c0e0390380e7b02409c82090827240902720824209c9c80902720824209c902409c82090827272e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p15 : run (boxS T false false) 60 524288 1572864 524288 524288 32768 40960 0x1070c83041e4320c1079e041c32010790c8041e7b2 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p16 : run (boxS T false false) 60 524288 1572864 524288 524288 40960 49152 0xe09082703240c9e0824209c0c90327b2 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p17 : run (boxS T false false) 60 524288 1572864 524288 524288 49152 57344 0x2039080e72080e42039cb2 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
