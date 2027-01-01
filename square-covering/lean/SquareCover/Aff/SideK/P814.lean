import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2353 : run (boxR T) 60 1703936 1310720 131072 262144 114688 122880 0x1304e021c8430e0c3930c38324e0c38241c1030e79c10c84c1030e7810c38327021e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2354 : run (boxR T) 60 1900544 1179648 65536 131072 114688 122880 0xc9c0c87830e7030e0c9e0321c904c0c3938130e0c39070c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
