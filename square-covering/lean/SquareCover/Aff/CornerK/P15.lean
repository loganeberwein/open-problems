import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p39 : run (boxS T false false) 60 524288 1572864 524288 524288 49152 57344 0x320c10790c83041e720c83041e4320c1079cb2 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p40 : run (boxS T false false) 60 524288 1572864 524288 524288 57344 65536 0x41c90107272010724041c9cb2 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p41 : run (boxS T false false) 60 1179648 262144 131072 262144 0 8192 0x701e01c07908241304e0c139c20904c1381304e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
