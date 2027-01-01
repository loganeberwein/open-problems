import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p42 : run (boxS T false false) 60 1441792 262144 131072 262144 0 8192 0x701e01c07908241304e0c39c20904c13830e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p43 : run (boxS T false false) 60 1310720 786432 262144 262144 0 8192 0x8270209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p44 : run (boxS T false false) 60 1703936 262144 131072 262144 0 8192 0x701e01c07908241304e0c39c20904c13830e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
