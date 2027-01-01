import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2400 : run (boxR T) 60 786432 524288 262144 524288 131072 139264 0xc3930c3830e4e030e0c39c0c38327b0c824c20908278070241ee04c20938301ec30e0c3930c8324e041cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2401 : run (boxR T) 60 1310720 262144 262144 262144 131072 139264 0x20209c0827b0c80827030e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2402 : run (boxR T) 60 1310720 786432 262144 262144 131072 139264 0x130e0c841c078027009e4039c0701e01c90c3830e7b0841c209027807210c3830e70430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
