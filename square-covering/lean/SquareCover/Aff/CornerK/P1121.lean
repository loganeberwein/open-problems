import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3002 : run (boxR T) 60 131072 1310720 131072 262144 196608 204800 0x2103870c3830e4209e082432090380e704320c9e0430e0c9c0879c20901c0780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3003 : run (boxR T) 60 327680 1179648 65536 131072 196608 204800 0x10c383270e0321c9024c1382130e41c30e0c393830e0c3930c8324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3004 : run (boxR T) 60 458752 1114112 65536 65536 196608 204800 0x30e0c390c3830e70c8243209e0c8243209c04e039079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
