import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p6 : run (boxS T false false) 60 393216 786432 131072 262144 0 8192 0x3041e0c10790c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p7 : run (boxS T false false) 60 655360 262144 131072 262144 0 8192 0x701e01c07908241304e04c139c20904c1381304e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
