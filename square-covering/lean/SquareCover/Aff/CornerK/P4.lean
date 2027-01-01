import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p8 : run (boxS T false false) 60 917504 262144 131072 262144 0 8192 0x701e01c07908241304e04c139c20904c1381304e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p9 : run (boxS T false false) 60 786432 786432 262144 262144 0 8192 0x108270380e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p10 : run (boxS T false false) 60 131072 262144 131072 262144 8192 16384 0x320c90c832720c3830e430e0c39c904c8324c83041e0c1079327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
