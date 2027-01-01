import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p45 : run (boxS T false false) 60 1966080 262144 131072 262144 0 8192 0x701e01c07908241304e0c39c20904c13830e782090209c0827808270209e7082408270209e0209c08279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p46 : run (boxS T false false) 60 1835008 786432 262144 262144 0 8192 0x8270209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p47 : run (boxS T false false) 60 1310720 262144 262144 262144 8192 16384 0x8270209e01c0790c3830e4c30e0c393830e0930c3824e70209c082780701e430e0c3930c3830e4e0c3824c30e0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
