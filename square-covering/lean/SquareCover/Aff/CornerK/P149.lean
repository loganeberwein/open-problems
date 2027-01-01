import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p401 : run (boxS T true false) 60 8110080 131072 147456 131072 8192 16384 0x30e0c393030e4c0c93830e0c3930c8324e4e0c1030e780380e7030e0c39e4c30e09013270c841e0824c3939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p402 : run (boxS T true false) 60 8110080 393216 147456 131072 8192 16384 0x10380e70400e1e0c079e0420c9c20c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
