import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2 : run (boxS T false false) 60 131072 393216 131072 131072 0 8192 0x30e0390c3830e7041c8324107201c9e0380e40e039c30824209e0c0e0390380e790c2090827830380e40e039e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3 : run (boxS T false false) 60 393216 262144 131072 262144 0 8192 0x7041e01c107908241304e04c139c20904c1381304e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
